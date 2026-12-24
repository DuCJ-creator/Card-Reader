/*
 * 閱卷析 OMR 讀卡引擎（OC1000502-100，100 題 A–E）
 *
 * 原則：先定位、再讀取，定位不到就不硬猜。
 * 1. 偵測答案卡左右兩側的黑色定位標記（timing marks）。
 * 2. 用最後 25 列標記對齊答案區每一列，左右標記中心對齊水平方向，
 *    並以線性內插校正掃描傾斜；標記中心隨列的漂移用迴歸校正旋轉。
 * 3. 每個格子以「中性色黑暗程度」計分（排除紅色印刷線），
 *    並以該頁定位標記的黑、白基準正規化，淡掃描也能分開。
 * 4. 分數落在灰色地帶的題目一律標記待確認，不自動當成答案或空白。
 */
(function (global) {
  'use strict';

  var LETTERS = ['A', 'B', 'C', 'D', 'E'];
  // 選項 A 中心在左右定位標記中心之間的相對位置，及選項間距（相對值）。
  var OPTION_A_REL = [0.0829, 0.3187, 0.5545, 0.7903];
  var OPTION_STEP_REL = 0.0391;
  // 身分欄（年級／班級／座號）格子中心相對位置。
  var GRADE_REL = [0.210, 0.247, 0.284];
  var DIGIT_START_REL = 0.166;
  var DIGIT_STEP_REL = 0.0379;

  function median(values) {
    if (!values.length) return 0;
    var sorted = values.slice().sort(function (a, b) { return a - b; });
    var mid = Math.floor(sorted.length / 2);
    return sorted.length % 2 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
  }

  function clamp(v, lo, hi) { return Math.max(lo, Math.min(hi, v)); }

  function luminance(data, i) {
    return data[i] * 0.299 + data[i + 1] * 0.587 + data[i + 2] * 0.114;
  }

  function saturation(data, i) {
    var r = data[i], g = data[i + 1], b = data[i + 2];
    return Math.max(r, g, b) - Math.min(r, g, b);
  }

  // 定位標記是中性黑；紅色印刷線飽和度高，排除。
  // 門檻依該頁黑白基準調整，淡掃描的標記也能偵測。
  function isMarkPixel(data, i, lumThreshold) {
    return luminance(data, i) < lumThreshold && saturation(data, i) < 75;
  }

  /*
   * 在左／右邊緣條帶內，用列投影找定位標記的中心 y（相對高度）。
   * 標記寬約 0.024w、高約 0.0066h；太薄的橫線（表格線）會被高度過濾掉。
   */
  function detectMarks(img, x0rel, x1rel, lumThreshold) {
    var w = img.width, h = img.height, data = img.data;
    var x0 = Math.max(0, Math.floor(x0rel * w));
    var x1 = Math.min(w, Math.ceil(x1rel * w));
    var threshold = img.width * 0.011;
    var runs = [];
    var y = 0;
    var rowCount = new Int32Array(h);
    for (var yy = 0; yy < h; yy++) {
      var count = 0;
      var base = yy * w * 4;
      for (var x = x0; x < x1; x++) {
        if (isMarkPixel(data, base + x * 4, lumThreshold)) count++;
      }
      rowCount[yy] = count;
    }
    while (y < h) {
      if (rowCount[y] > threshold) {
        var start = y;
        while (y < h && rowCount[y] > threshold) y++;
        var height = y - start;
        if (height >= h * 0.0025 && height <= h * 0.014) {
          runs.push((start + y - 1) / 2 / h);
        }
      } else {
        y++;
      }
    }
    // 合併相距極近的重複偵測。
    var merged = [];
    runs.forEach(function (cy) {
      if (merged.length && cy - merged[merged.length - 1] < 0.008) {
        merged[merged.length - 1] = (merged[merged.length - 1] + cy) / 2;
      } else {
        merged.push(cy);
      }
    });
    return merged;
  }

  // 某列定位標記的水平中心（px）；找不到回傳 null。
  function markCenterX(img, x0rel, x1rel, cyRel, lumThreshold, preferRight) {
    var w = img.width, h = img.height, data = img.data;
    var x0 = Math.max(0, Math.floor(x0rel * w));
    var x1 = Math.min(w, Math.ceil(x1rel * w));
    var y0 = Math.max(0, Math.floor((cyRel - 0.0035) * h));
    var y1 = Math.min(h, Math.ceil((cyRel + 0.0035) * h));
    var rows = Math.max(1, y1 - y0);
    var colCount = new Int32Array(x1 - x0);
    for (var y = y0; y < y1; y++) {
      var base = y * w * 4;
      for (var x = x0; x < x1; x++) {
        if (isMarkPixel(data, base + x * 4, lumThreshold)) colCount[x - x0]++;
      }
    }
    var best = null;
    var x = 0;
    while (x < colCount.length) {
      if (colCount[x] > rows * 0.5) {
        var start = x;
        while (x < colCount.length && colCount[x] > rows * 0.5) x++;
        var width = x - start;
        if (width >= w * 0.01 && width <= w * 0.05) {
          var center = x0 + (start + x - 1) / 2;
          // 定位標記在最外側；內側可能是填塗的格子。
          if (!best || (preferRight ? center > best.center : center < best.center)) {
            best = { center: center, width: width };
          }
        }
      } else {
        x++;
      }
    }
    return best ? best.center : null;
  }

  // x 對 y 的線性迴歸（校正旋轉造成的標記中心漂移），斜率加以限制。
  function fitX(points, fallbackX) {
    if (points.length < 3) return function () { return fallbackX; };
    var n = points.length, sumY = 0, sumX = 0, sumYY = 0, sumYX = 0;
    points.forEach(function (p) {
      sumY += p.y; sumX += p.x; sumYY += p.y * p.y; sumYX += p.y * p.x;
    });
    var denom = n * sumYY - sumY * sumY;
    var slope = denom ? (n * sumYX - sumY * sumX) / denom : 0;
    slope = clamp(slope, -0.08, 0.08);
    var intercept = (sumX - slope * sumY) / n;
    return function (y) { return intercept + slope * y; };
  }

  function validRows(rows) {
    if (rows.length !== 25) return false;
    var gaps = [];
    for (var i = 1; i < rows.length; i++) gaps.push(rows[i] - rows[i - 1]);
    var step = median(gaps);
    if (step < 0.016 || step > 0.034) return false;
    return gaps.every(function (g) { return g > step * 0.7 && g < step * 1.35; });
  }

  /*
   * 從偵測到的標記中找出符合版型的答案區候選：連續 25 列、間距規律，
   * 且上方緊鄰 7 列身分欄標記、兩區之間有較大間隔者優先。
   * 頁面邊緣雜訊或頁尾文字造成的假標記會因此被排除。
   */
  function rowCandidates(marks) {
    var candidates = [];
    for (var start = 0; start + 25 <= marks.length; start++) {
      var rows = marks.slice(start, start + 25);
      if (!validRows(rows)) continue;
      if (rows[0] < 0.22 || rows[0] > 0.48 || rows[24] < 0.72 || rows[24] > 0.99) continue;
      var step = median(rows.slice(1).map(function (v, i) { return v - rows[i]; }));
      var score = 0;
      var header = marks.slice(Math.max(0, start - 7), start);
      if (header.length === 7) {
        var headerGaps = header.slice(1).map(function (v, i) { return v - header[i]; });
        var headerRegular = headerGaps.every(function (g) {
          return g > step * 0.7 && g < step * 1.35;
        });
        var gapBefore = rows[0] - header[6];
        if (headerRegular && gapBefore > step * 1.2 && gapBefore < step * 2.2) score += 20;
      } else if (start >= 1) {
        var gap = rows[0] - marks[start - 1];
        if (gap > step * 1.2 && gap < step * 2.2) score += 5;
      }
      candidates.push({ rows: rows, header: header.length === 7 ? header : null, step: step, score: score });
    }
    return candidates.sort(function (a, b) { return b.score - a.score; });
  }

  /*
   * 對齊一頁：回傳答案區 25 列的左右標記 y、身分欄 7 列標記 y，
   * 以及左右標記中心 x 隨 y 的函數。對齊失敗回傳 null。
   */
  function align(img, levels) {
    var lumThreshold = clamp(levels.black + (levels.white - levels.black) * 0.5, 110, 200);
    var left = detectMarks(img, 0, 0.17, lumThreshold);
    var right = detectMarks(img, 0.83, 1, lumThreshold);
    var leftCandidates = rowCandidates(left);
    var rightCandidates = rowCandidates(right);
    if (!leftCandidates.length || !rightCandidates.length) return null;

    var pairs = [];
    leftCandidates.forEach(function (lc) {
      rightCandidates.forEach(function (rc) {
        var diff = 0;
        for (var i = 0; i < 25; i++) diff += Math.abs(lc.rows[i] - rc.rows[i]);
        diff /= 25;
        if (diff < 0.02) {
          pairs.push({ left: lc, right: rc, score: lc.score + rc.score - diff * 1000 });
        }
      });
    });
    pairs.sort(function (a, b) { return b.score - a.score; });

    var h = img.height;
    for (var p = 0; p < pairs.length; p++) {
      var rowsL = pairs[p].left.rows;
      var rowsR = pairs[p].right.rows;
      var leftPoints = [], rightPoints = [];
      for (var r = 0; r < 25; r++) {
        var lx = markCenterX(img, 0, 0.17, rowsL[r], lumThreshold, false);
        var rx = markCenterX(img, 0.83, 1, rowsR[r], lumThreshold, true);
        if (lx !== null) leftPoints.push({ y: rowsL[r] * h, x: lx });
        if (rx !== null) rightPoints.push({ y: rowsR[r] * h, x: rx });
      }
      if (leftPoints.length < 20 || rightPoints.length < 20) continue;
      var xL = fitX(leftPoints, median(leftPoints.map(function (pt) { return pt.x; })));
      var xR = fitX(rightPoints, median(rightPoints.map(function (pt) { return pt.x; })));
      var midY = rowsL[12] * h;
      var span = xR(midY) - xL(midY);
      if (span < img.width * 0.6 || span > img.width * 0.97) continue;
      var headerOk = pairs[p].left.header && pairs[p].right.header &&
        pairs[p].left.score >= 20 && pairs[p].right.score >= 20;
      return {
        rowsL: rowsL,
        rowsR: rowsR,
        headerL: headerOk ? pairs[p].left.header : null,
        headerR: headerOk ? pairs[p].right.header : null,
        xL: xL,
        xR: xR,
        step: pairs[p].left.step,
        marksFound: { left: left.length, right: right.length }
      };
    }
    return null;
  }

  // 定位失敗時的固定版面（僅供草稿，全部標記待確認）。
  function fallbackAlign(img) {
    var rows = [];
    for (var i = 0; i < 25; i++) rows.push(0.362 + i * 0.02372);
    var header = [];
    for (var j = 0; j < 7; j++) header.push(0.181 + j * 0.0238);
    return {
      rowsL: rows,
      rowsR: rows.slice(),
      headerL: header,
      headerR: header.slice(),
      xL: function () { return img.width * 0.0617; },
      xR: function () { return img.width * 0.9434; },
      step: 0.02372,
      marksFound: { left: 0, right: 0 }
    };
  }

  // 該頁的黑／白基準：黑取定位標記條帶的暗部，白取全頁亮部。
  function pageLevels(img) {
    var w = img.width, h = img.height, data = img.data;
    var darkSamples = [];
    var x0 = Math.floor(w * 0.03), x1 = Math.ceil(w * 0.09);
    for (var y = 0; y < h; y += 2) {
      for (var x = x0; x < x1; x += 2) {
        var lum = luminance(data, (y * w + x) * 4);
        if (lum < 170) darkSamples.push(lum);
      }
    }
    var lightSamples = [];
    for (var yy = 0; yy < h; yy += 7) {
      for (var xx = 0; xx < w; xx += 7) {
        lightSamples.push(luminance(data, (yy * w + xx) * 4));
      }
    }
    lightSamples.sort(function (a, b) { return a - b; });
    var white = lightSamples[Math.floor(lightSamples.length * 0.9)] || 255;
    darkSamples.sort(function (a, b) { return a - b; });
    var black = darkSamples.length
      ? darkSamples[Math.floor(darkSamples.length * 0.1)]
      : 0;
    if (white - black < 60) black = Math.max(0, white - 60);
    return { white: white, black: black };
  }

  /*
   * 格子計分：取樣窗內中性色像素的平均黑暗程度（0–1）。
   * 紅色印刷（格線、選項字母旁的紅字）飽和度高，不計分。
   */
  function cellScore(img, levels, cx, cy, rx, ry) {
    var w = img.width, h = img.height, data = img.data;
    var x0 = Math.max(0, Math.floor(cx - rx));
    var x1 = Math.min(w, Math.ceil(cx + rx));
    var y0 = Math.max(0, Math.floor(cy - ry));
    var y1 = Math.min(h, Math.ceil(cy + ry));
    var range = Math.max(40, levels.white - levels.black);
    var sum = 0, count = 0;
    for (var y = y0; y < y1; y++) {
      var base = y * w * 4;
      for (var x = x0; x < x1; x++) {
        var i = base + x * 4;
        if (saturation(data, i) < 55) {
          sum += clamp((levels.white - 12 - luminance(data, i)) / range, 0, 1);
        }
        count++;
      }
    }
    return count ? sum / count : 0;
  }

  // 相對位置 relX（0=左標記中心，1=右標記中心）在某列的實際像素座標。
  function pointAt(img, alignment, relX, rowL, rowR) {
    var h = img.height;
    var yMid = (rowL + rowR) / 2 * h;
    var xl = alignment.xL(yMid);
    var xr = alignment.xR(yMid);
    return {
      x: xl + relX * (xr - xl),
      y: (rowL + (rowR - rowL) * relX) * h,
      span: xr - xl
    };
  }

  function decideQuestion(scores, strong, weak) {
    var max = Math.max.apply(null, scores);
    var chosen = [];
    scores.forEach(function (score, i) {
      if (score >= strong && score >= max * 0.45) chosen.push(i);
    });
    var uncertain = false;
    if (max >= weak && max < strong) uncertain = true; // 可能太淡的填塗
    scores.forEach(function (score, i) {
      // 未選上卻有明顯痕跡：可能是第二個答案、擦拭不淨或污點。
      if (chosen.indexOf(i) === -1 && score >= weak && score >= max * 0.35) {
        uncertain = true;
      }
    });
    if (chosen.length > 2) uncertain = true;
    return {
      answer: chosen.map(function (i) { return LETTERS[i]; }).join(''),
      chosen: chosen,
      uncertain: uncertain,
      max: max
    };
  }

  function decideSingle(scores, strong) {
    var sorted = scores
      .map(function (score, i) { return { score: score, index: i }; })
      .sort(function (a, b) { return b.score - a.score; });
    var top = sorted[0];
    var second = sorted[1] ? sorted[1].score : 0;
    if (top.score >= strong && top.score - second >= 0.06) return top.index;
    return null;
  }

  function drawPreview(canvas, marks) {
    try {
      var copy = document.createElement('canvas');
      copy.width = canvas.width;
      copy.height = canvas.height;
      var ctx = copy.getContext('2d');
      if (!ctx) return canvas.toDataURL('image/jpeg', 0.55);
      ctx.drawImage(canvas, 0, 0);
      marks.forEach(function (mark) {
        ctx.beginPath();
        ctx.ellipse(mark.x, mark.y, mark.rx, mark.ry, 0, 0, Math.PI * 2);
        ctx.lineWidth = Math.max(3, canvas.width * 0.0028);
        ctx.strokeStyle = mark.uncertain ? '#e07b1f' : '#0a7d4f';
        ctx.stroke();
      });
      return copy.toDataURL('image/jpeg', 0.72);
    } catch (e) {
      return canvas.toDataURL('image/jpeg', 0.55);
    }
  }

  /*
   * 讀取一頁答案卡。
   * canvas: 已渲染的頁面畫布；questionCount: 本次題數；
   * sensitivity: 劃記靈敏度 0.06–0.18（預設 0.10，越小越容易判定有填塗）。
   */
  function readCard(canvas, questionCount, sensitivity) {
    var ctx = canvas.getContext('2d', { willReadFrequently: true });
    if (!ctx) throw new Error('無法讀取掃描影像');
    var img = ctx.getImageData(0, 0, canvas.width, canvas.height);
    return readImageData(img, questionCount, sensitivity, canvas);
  }

  function readImageData(img, questionCount, sensitivity, canvas) {
    var sens = typeof sensitivity === 'number' ? sensitivity : 0.1;
    var strong = 0.06 + sens;        // 預設 0.16
    var weak = strong * 0.7;         // 預設約 0.11
    var levels = pageLevels(img);
    var alignment = align(img, levels);
    var aligned = !!alignment;
    if (!alignment) alignment = fallbackAlign(img);
    var ry = alignment.step * img.height * 0.1;

    var answers = [];
    var uncertain = [];
    var allScores = [];
    var cellPoints = [];
    var previewMarks = [];

    for (var q = 0; q < questionCount; q++) {
      var column = Math.floor(q / 25);
      var row = q % 25;
      var scores = [];
      var points = [];
      for (var option = 0; option < 5; option++) {
        var relX = OPTION_A_REL[column] + option * OPTION_STEP_REL;
        var point = pointAt(img, alignment, relX, alignment.rowsL[row], alignment.rowsR[row]);
        points.push(point);
        scores.push(cellScore(img, levels, point.x, point.y, point.span * 0.0085, ry));
      }
      var decision = decideQuestion(scores, strong, weak);
      answers.push(decision.answer);
      allScores.push(scores);
      cellPoints.push(points.map(function (point) {
        return { x: point.x / img.width, y: point.y / img.height };
      }));
      if (!aligned || decision.uncertain) uncertain.push(q + 1);
      decision.chosen.forEach(function (option) {
        previewMarks.push({
          x: points[option].x,
          y: points[option].y,
          rx: points[option].span * 0.016,
          ry: alignment.step * img.height * 0.2,
          uncertain: decision.uncertain || !aligned
        });
      });
      if (decision.uncertain && !decision.chosen.length) {
        var bestOption = scores.indexOf(decision.max);
        previewMarks.push({
          x: points[bestOption].x,
          y: points[bestOption].y,
          rx: points[bestOption].span * 0.016,
          ry: alignment.step * img.height * 0.2,
          uncertain: true
        });
      }
    }

    // 身分欄：年級、班級（十／個）、座號（十／個）。
    var grade = '';
    var classNo = '';
    var seat = 0;
    var identityUncertain = 0;
    if (alignment.headerL) {
      var headerScores = function (headerRow, relXs) {
        // 身分欄格子中心比定位標記略高約 0.19 列距。
        var offset = alignment.step * 0.19;
        return relXs.map(function (relX) {
          var point = pointAt(
            img, alignment, relX,
            alignment.headerL[headerRow] - offset,
            alignment.headerR[headerRow] - offset
          );
          return cellScore(img, levels, point.x, point.y, point.span * 0.0085, ry);
        });
      };
      var digitRel = [];
      for (var d = 0; d < 10; d++) digitRel.push(DIGIT_START_REL + d * DIGIT_STEP_REL);
      var gradePick = decideSingle(headerScores(0, GRADE_REL), strong);
      var classTens = decideSingle(headerScores(1, digitRel), strong);
      var classOnes = decideSingle(headerScores(2, digitRel), strong);
      var seatTens = decideSingle(headerScores(3, digitRel), strong);
      var seatOnes = decideSingle(headerScores(4, digitRel), strong);
      if (gradePick !== null) grade = String(gradePick + 1); else identityUncertain++;
      if (classTens !== null && classOnes !== null) {
        classNo = String(classTens * 10 + classOnes);
      } else identityUncertain++;
      if (seatTens !== null && seatOnes !== null) {
        seat = seatTens * 10 + seatOnes;
      } else identityUncertain++;
    } else {
      identityUncertain = 3;
    }

    var confidence = aligned
      ? Math.max(35, Math.round(100 - uncertain.length / Math.max(1, questionCount) * 100 - identityUncertain * 2))
      : 35;

    return {
      grade: grade,
      classNo: classNo,
      seat: seat,
      answers: answers,
      confidence: confidence,
      uncertain: uncertain,
      aligned: aligned,
      marksFound: alignment.marksFound,
      identityUncertain: identityUncertain,
      scores: allScores,
      cellPoints: cellPoints,
      preview: canvas ? drawPreview(canvas, previewMarks) : ''
    };
  }

  var api = {
    readCard: readCard,
    readImageData: readImageData,
    _internals: { detectMarks: detectMarks, align: align, markCenterX: markCenterX }
  };
  global.__omr = api;
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
})(typeof window !== 'undefined' ? window : globalThis);
