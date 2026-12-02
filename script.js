const CONFIG = {
  imageSrc: "portrait.png",

  // 1. Render Style:
  //    "hybrid"  -> Sharp density dots in shadows/outlines + readable custom words on skin/highlights (recommended)
  //    "classic" -> Pure classic ASCII density ramp (" .:-=+*#%@") matching the reference video exactly
  renderStyle: "hybrid",
  words: ["AKSHITA", "TANNU", "BAUNI", "PRIVACY"],
  wordSeparator: "·",

  // 2. Smart Portrait Framing (crops tightly to her head, hair & hands — no Photoshop needed)
  //    Set x:0, y:0, w:1, h:1 if you ever swap in an already closely-cropped photo
  crop: { x: 0.22, y: 0.00, w: 0.62, h: 0.52 },

  // 3. Main Birthday Banner
  birthdayMessage: "HAPPY BIRTHDAY AKSHITA",
  birthdaySubtext: "07 . 12 . 2026",
  birthdayRevealDelay: 1700,

  // 4. Personal Typewriter Letter ([N] Note)
  noteMessage:
    "Happy Birthday Bhaiuuu!!! 🫶🫶❤️❤️\n\n" +
    "Wishing you another year of baunapan and privacy (>ᴗ•)\n\n" +
    "Beta party chaiye mujheee hainaaaaaaaaaa!!!!",
  noteSignoff: "— from Pritvi ",

  // 5. Detail & Local Contrast Tuning (gives crisp eyes, brows, nose & lips)
  fontSize: 3,             // Try 5.0 for ultra-fine detail, 6.2 for chunkier retro video look
  maxGridSlots: 15000,     // Keeps 60 FPS smooth on large displays
  mobileGridSlots: 14000,  // Matches desktop facial detail on mobile screens
  charWidthRatio: 0.62,
  charHeightRatio: 0.90,
  blackCutoff: 0.035,
  shadowLift: 0.66,        // Balances side-lit darker half of her face
  detailBoost: 1.45,       // Sharpens high-detail landmarks (pupils, lashes, brows, mouth)
  finalContrast: 1.44,     // Carves crisp dark features against bright skin planes

  // 6. Automatic Zoom & Eye-Glide Camera (calibrated to the cropped face)
  autoEyePan: true,
  eyePanDelay: 2900,
  eyeZoomLevel: 1.75,      // Tight, legible close-up glide across her eyes (desktop)
  mobileEyeZoomLevel: 1.58,// Slightly wider close-up so both eyes stay framed on narrow phones
  eyeStartX: 0.41,         // Viewer-left eye inside crop
  eyeEndX: 0.56,           // Viewer-right eye inside crop
  eyeStartY: 0.36,         // Left eye height
  eyeEndY: 0.46,           // Right eye height (follows her slight head tilt)
  eyeCycleSec: 13,

  // 7. Waterfall Intro & Ambient Living Light
  revealDuration: 2400,
  settleDuration: 420,
  shimmerIntensity: 0.11,
  scanlineSpeed: 0.00022,
  scanlineWidth: 48,
  scanlineBoost: 0.30,

  // 8. Local-Only Cursor/Touch Ripple Physics
  mouseRadius: 85,
  mobileTouchRadius: 62,
  mouseForce: 1300,
  springK: 155,
  damping: 15
};

const canvas = document.getElementById("asciiCanvas") || document.getElementById("dotCanvas");
const ctx = canvas.getContext("2d", { alpha: false });

const birthdayWrap = document.getElementById("birthday-wrap");
const birthdayTextEl = document.getElementById("birthday-text");
const birthdaySubEl = document.getElementById("birthday-sub");
const controlsBar = document.getElementById("controls-bar");

// Note overlay elements
const noteOverlay = document.getElementById("note-overlay");
const noteCard = document.getElementById("note-card");
const noteTypedEl = document.getElementById("note-typed");
const noteStatusEl = document.getElementById("note-status");
const noteSignoffEl = document.getElementById("note-signoff");
const noteCloseBtn = document.getElementById("note-close");
const noteDot = document.getElementById("note-dot");

// Character tables
const CLASSIC_RAMP = " .'`^\",:;Il!i><~+_-?][}{1)(|/tfjrxnuvczXYUJCLQ0OZmwqpdbkhao*#MW&8%B@$";
const SHADOW_RAMP = " .:-=+";
const WORD_STREAM =
  CONFIG.words.map((w) => w.toUpperCase()).join(CONFIG.wordSeparator) + CONFIG.wordSeparator;
const DECODE_GLYPHS = CONFIG.words.join("").toUpperCase();

const ALL_CHARS = Array.from(
  new Set((WORD_STREAM + SHADOW_RAMP + CLASSIC_RAMP).split(""))
);
const CHAR_TO_COL = new Map(ALL_CHARS.map((ch, i) => [ch, i]));
const SHADOW_COLS = SHADOW_RAMP.split("").map((ch) => CHAR_TO_COL.get(ch) ?? 0);
const CLASSIC_COLS = CLASSIC_RAMP.split("").map((ch) => CHAR_TO_COL.get(ch) ?? 0);

const SHADE_LEVELS = 24;
const ATLAS_SCALE = 2.4;
const SPRITE_PAD = 1.38;

// Precomputed 1024-step sine lookup table
const LUT_SIZE = 1024;
const LUT_MASK = LUT_SIZE - 1;
const SIN_LUT = new Float32Array(LUT_SIZE);
for (let i = 0; i < LUT_SIZE; i++) {
  SIN_LUT[i] = Math.sin((i / LUT_SIZE) * Math.PI * 2);
}

let glyphAtlas = null;
let spriteW = 12;
let spriteH = 16;
let activeFontSize = CONFIG.fontSize;
let activeCharW = 4;
let activeCharH = 5;
let activeIsMobile = false;

let cells = [];
let gridIndex = null;
let gridCols = 0;
let gridRows = 0;
let movingCells = [];

let loadedImage = null;
let animationId = null;
let startTime = 0;
let lastTime = 0;
let notePausedAt = 0;
let decodeTimeout = null;
let decodeInterval = null;
let typeTimeout = null;
let resizeTimer = null;
let lastViewportW = 0;
let lastViewportH = 0;

let portraitBounds = { x: 0, y: 0, w: 1, h: 1 };
const camera = { x: 0, y: 0 };

const state = {
  scanlineEnabled: true,
  cinematicZoom: CONFIG.autoEyePan,
  noteOpen: false,
  noteOpenedOnce: false,
  zoom: 1,
  targetZoom: 1
};

const mouse = { x: -9999, y: -9999, active: false };

function clamp(v, min, max) {
  return Math.max(min, Math.min(max, v));
}

function smoothstep(t) {
  const c = clamp(t, 0, 1);
  return c * c * (3 - 2 * c);
}

/* =========================================================
   FAST SEPARABLE BOX BLUR FOR LOCAL CONTRAST & EDGE DETAIL
   ========================================================= */
function separableBoxBlur(src, width, height, radius) {
  const tmp = new Float32Array(width * height);
  const out = new Float32Array(width * height);

  // Horizontal pass
  for (let y = 0; y < height; y++) {
    const row = y * width;
    for (let x = 0; x < width; x++) {
      const x0 = x - radius < 0 ? 0 : x - radius;
      const x1 = x + radius >= width ? width - 1 : x + radius;
      let sum = 0;
      for (let k = x0; k <= x1; k++) sum += src[row + k];
      tmp[row + x] = sum / (x1 - x0 + 1);
    }
  }

  // Vertical pass
  for (let x = 0; x < width; x++) {
    for (let y = 0; y < height; y++) {
      const y0 = y - radius < 0 ? 0 : y - radius;
      const y1 = y + radius >= height ? height - 1 : y + radius;
      let sum = 0;
      for (let k = y0; k <= y1; k++) sum += tmp[k * width + x];
      out[y * width + x] = sum / (y1 - y0 + 1);
    }
  }

  return out;
}

/* =========================================================
   PRE-RENDERED GLYPH ATLAS (SCALED FOR HIGH-DPI MOBILE SCREENS)
   ========================================================= */
function buildGlyphAtlas(fontSize, charW, charH, dpr = 1.5) {
  const drawW = charW * SPRITE_PAD;
  const drawH = charH * SPRITE_PAD;
  const atlasScale = Math.max(ATLAS_SCALE, dpr * 2.0);

  spriteW = Math.ceil(drawW * atlasScale);
  spriteH = Math.ceil(drawH * atlasScale);

  glyphAtlas = document.createElement("canvas");
  glyphAtlas.width = spriteW * ALL_CHARS.length;
  glyphAtlas.height = spriteH * SHADE_LEVELS;
  const actx = glyphAtlas.getContext("2d");

  actx.textAlign = "center";
  actx.textBaseline = "middle";

  const isHybrid = CONFIG.renderStyle === "hybrid";

  for (let lvl = 0; lvl < SHADE_LEVELS; lvl++) {
    const t = lvl / (SHADE_LEVELS - 1);
    const shade = Math.round(32 + t * 223);

    // Scale both weight and font size with brightness so bright facial planes feel solid like the video
    const sizeScale = isHybrid ? 0.72 + t * 0.44 : 0.90 + t * 0.22;
    const weight = lvl >= 14 ? "700" : "400";
    const scaledFont = fontSize * atlasScale * sizeScale;

    actx.font = `${weight} ${scaledFont}px "Consolas", "Courier New", monospace`;
    actx.fillStyle = `rgb(${shade},${shade},${shade})`;

    if (lvl >= 19) {
      actx.shadowColor = `rgba(255,255,255,${((lvl - 18) / 5) * 0.45})`;
      actx.shadowBlur = 4;
    } else {
      actx.shadowColor = "transparent";
      actx.shadowBlur = 0;
    }

    const cy = lvl * spriteH + spriteH * 0.5;
    for (let col = 0; col < ALL_CHARS.length; col++) {
      let ch = ALL_CHARS[col];
      if (ch === CONFIG.wordSeparator && lvl >= 15) ch = "•";
      const cx = col * spriteW + spriteW * 0.5;
      actx.fillText(ch, cx, cy);
    }
  }
}

/* =========================================================
   TYPEWRITER BIRTHDAY LETTER OVERLAY ([N] Note)
   ========================================================= */
function startLetterTypewriter() {
  clearTimeout(typeTimeout);
  const text = CONFIG.noteMessage;
  let i = 0;

  noteTypedEl.textContent = "";
  noteStatusEl.textContent = "TRANSMITTING...";
  noteSignoffEl.textContent = "";

  function step() {
    if (!state.noteOpen) return;

    if (i < text.length) {
      const ch = text[i];
      noteTypedEl.textContent += ch;
      i++;

      let delay = 26 + Math.random() * 18;
      if (ch === "," || ch === "—") delay = 180;
      else if (ch === "." || ch === "!" || ch === "?") delay = 320;
      else if (ch === "\n") delay = 240;

      typeTimeout = setTimeout(step, delay);
    } else {
      noteStatusEl.textContent = "EOF // COMPLETE";
      noteSignoffEl.textContent = CONFIG.noteSignoff;
    }
  }

  typeTimeout = setTimeout(step, 260);
}

function toggleNoteOverlay(forceState) {
  const next = typeof forceState === "boolean" ? forceState : !state.noteOpen;
  if (next === state.noteOpen) return;

  state.noteOpen = next;
  document.body.classList.toggle("note-open", next);
  noteOverlay.classList.toggle("open", next);
  noteOverlay.setAttribute("aria-hidden", String(!next));

  if (next) {
    state.noteOpenedOnce = true;
    noteDot.classList.remove("unread");
    notePausedAt = performance.now();
    if (animationId) {
      cancelAnimationFrame(animationId);
      animationId = null;
    }
    startLetterTypewriter();
  } else {
    clearTimeout(typeTimeout);
    if (notePausedAt > 0) {
      startTime += performance.now() - notePausedAt;
      notePausedAt = 0;
    }
    lastTime = performance.now();
    if (loadedImage && !animationId) {
      animationId = requestAnimationFrame(render);
    }
  }

  updateControlsUI();
}

noteCard.addEventListener("click", (e) => {
  if (e.target.closest("#note-close")) return;
  if (noteTypedEl.textContent.length < CONFIG.noteMessage.length) {
    clearTimeout(typeTimeout);
    noteTypedEl.textContent = CONFIG.noteMessage;
    noteStatusEl.textContent = "EOF // COMPLETE";
    noteSignoffEl.textContent = CONFIG.noteSignoff;
  }
});

noteOverlay.addEventListener("click", (e) => {
  if (e.target === noteOverlay) toggleNoteOverlay(false);
});

noteCloseBtn.addEventListener("click", () => toggleNoteOverlay(false));

/* =========================================================
   BIRTHDAY BANNER DECODE & MINIMAL HUD
   ========================================================= */
function triggerBirthdayDecode() {
  clearTimeout(decodeTimeout);
  clearInterval(decodeInterval);

  birthdayWrap.classList.remove("visible");
  birthdayTextEl.textContent = "";
  birthdaySubEl.textContent = CONFIG.birthdaySubtext;

  const target = CONFIG.birthdayMessage;

  decodeTimeout = setTimeout(() => {
    birthdayWrap.classList.add("visible");
    let lockedCount = 0;
    let tick = 0;

    decodeInterval = setInterval(() => {
      let out = "";
      for (let i = 0; i < target.length; i++) {
        if (target[i] === " ") {
          out += " ";
        } else if (i < lockedCount) {
          out += target[i];
        } else {
          out += DECODE_GLYPHS[Math.floor(Math.random() * DECODE_GLYPHS.length)];
        }
      }
      birthdayTextEl.textContent = out;

      tick++;
      if (tick % 2 === 0) lockedCount++;
      if (lockedCount > target.length) {
        birthdayTextEl.textContent = target;
        clearInterval(decodeInterval);
        if (!state.noteOpenedOnce) {
          noteDot.classList.add("unread");
        }
      }
    }, 38);
  }, CONFIG.birthdayRevealDelay);
}

function updateControlsUI() {
  const btns = controlsBar.querySelectorAll(".cmd-btn");
  btns.forEach((btn) => {
    const k = btn.dataset.key;
    if (k === "n") btn.classList.toggle("active", state.noteOpen);
    if (k === " ") btn.classList.toggle("active", state.cinematicZoom || state.targetZoom !== 1);
    if (k === "s") btn.classList.toggle("active", state.scanlineEnabled);
  });

  document.getElementById("lbl-scan").textContent = state.scanlineEnabled ? "ON" : "OFF";
  document.getElementById("lbl-zoom").textContent = state.cinematicZoom
    ? "Zoom: AUTO"
    : state.targetZoom !== 1
      ? `Zoom: ${state.targetZoom.toFixed(1)}x`
      : "Zoom";
}

/* =========================================================
   DETAIL-AWARE HYBRID ASCII PORTRAIT ENGINE
   ========================================================= */
function showStatus(message) {
  const vw = window.innerWidth;
  const vh = window.innerHeight;
  canvas.width = vw;
  canvas.height = vh;
  ctx.fillStyle = "#000";
  ctx.fillRect(0, 0, vw, vh);
  ctx.fillStyle = "#ff5555";
  ctx.font = '14px "Consolas", monospace';
  ctx.textAlign = "center";
  ctx.fillText(message, vw / 2, vh / 2);
}

function buildGrid(img) {
  const vw = window.innerWidth;
  const vh = window.innerHeight;
  const isMobile = vw < 768;

  activeIsMobile = isMobile;
  lastViewportW = vw;
  lastViewportH = vh;

  // Phones have narrow CSS width (~390px) but high physical pixel density (2.5x–3x)
  const dpr = Math.min(window.devicePixelRatio || 1, isMobile ? 3 : 1.5);

  canvas.width = Math.round(vw * dpr);
  canvas.height = Math.round(vh * dpr);
  canvas.style.width = `${vw}px`;
  canvas.style.height = `${vh}px`;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.imageSmoothingEnabled = true;
  ctx.imageSmoothingQuality = "high";

  // Source crop rectangle focusing tightly on head, face, hair, and hands
  const sx = Math.round(img.width * CONFIG.crop.x);
  const sy = Math.round(img.height * CONFIG.crop.y);
  const sw = Math.max(16, Math.round(img.width * CONFIG.crop.w));
  const sh = Math.max(16, Math.round(img.height * CONFIG.crop.h));
  const cropAspect = sw / sh;

  const hudReserve = isMobile ? 92 : 78;
  const maxW = vw * (isMobile ? 0.96 : 0.90);
  const maxH = (vh - hudReserve) * 0.92;

  let renderW = maxW;
  let renderH = renderW / cropAspect;
  if (renderH > maxH) {
    renderH = maxH;
    renderW = renderH * cropAspect;
  }

  let fontSize = CONFIG.fontSize;
  const slotCap = isMobile ? CONFIG.mobileGridSlots : CONFIG.maxGridSlots;
  const estSlots =
    (renderW / (fontSize * CONFIG.charWidthRatio)) *
    (renderH / (fontSize * CONFIG.charHeightRatio));
  if (estSlots > slotCap) {
    fontSize *= Math.sqrt(estSlots / slotCap);
  }

  activeFontSize = fontSize;
  activeCharW = activeFontSize * CONFIG.charWidthRatio;
  activeCharH = activeFontSize * CONFIG.charHeightRatio;

  buildGlyphAtlas(activeFontSize, activeCharW, activeCharH, dpr);

  gridCols = Math.max(20, Math.floor(renderW / activeCharW));
  gridRows = Math.max(20, Math.floor(renderH / activeCharH));

  const gridW = gridCols * activeCharW;
  const gridH = gridRows * activeCharH;
  const offsetX = (vw - gridW) / 2;
  const offsetY = (vh - hudReserve - gridH) / 2 + 8;

  portraitBounds = { x: offsetX, y: offsetY, w: gridW, h: gridH };

  camera.x = vw * 0.5;
  camera.y = vh * 0.5;
  state.zoom = 1;
  state.targetZoom = 1;

  // Sample cropped portrait into offscreen grid buffer
  const offscreen = document.createElement("canvas");
  offscreen.width = gridCols;
  offscreen.height = gridRows;
  const offCtx = offscreen.getContext("2d", { willReadFrequently: true });
  offCtx.fillStyle = "#000";
  offCtx.fillRect(0, 0, gridCols, gridRows);
  offCtx.drawImage(img, sx, sy, sw, sh, 0, 0, gridCols, gridRows);

  const { data } = offCtx.getImageData(0, 0, gridCols, gridRows);
  const total = gridCols * gridRows;
  const rawLum = new Float32Array(total);
  const mask = new Float32Array(total);
  const maskedLum = new Float32Array(total);

  for (let i = 0; i < total; i++) {
    const p = i * 4;
    const a = data[p + 3] / 255;
    const l = ((0.2126 * data[p] + 0.7152 * data[p + 1] + 0.0722 * data[p + 2]) / 255) * a;
    rawLum[i] = l;
    if (l > CONFIG.blackCutoff) {
      mask[i] = 1;
      maskedLum[i] = l;
    }
  }

  // Local illumination normalization + unsharp mask for razor-sharp facial landmarks
  const lumBlur = separableBoxBlur(maskedLum, gridCols, gridRows, 7);
  const maskBlur = separableBoxBlur(mask, gridCols, gridRows, 7);
  const fineBlur = separableBoxBlur(rawLum, gridCols, gridRows, 1);

  cells = [];
  movingCells = [];
  gridIndex = new Int32Array(total);
  gridIndex.fill(-1);

  const streamLen = WORD_STREAM.length;
  const shadowLen = SHADOW_COLS.length;
  const classicLen = CLASSIC_COLS.length;
  const isClassic = CONFIG.renderStyle === "classic";
  const radToLut = LUT_SIZE / (Math.PI * 2);

  for (let y = 0; y < gridRows; y++) {
    const ny = y / gridRows;
    const rowWordOffset = (y * 9) % streamLen;

    for (let x = 0; x < gridCols; x++) {
      const i = y * gridCols + x;
      if (mask[i] < 0.5) continue;

      const localMean = lumBlur[i] / (maskBlur[i] + 0.0001);
      const detail = rawLum[i] - fineBlur[i];

      // Equalize side lighting + sharpen eyes/brows/nose/lips + apply crisp S-curve
      const eq = (rawLum[i] / (0.38 + 0.72 * Math.max(localMean, 0.28))) * CONFIG.shadowLift;
      let lum = clamp(eq + detail * CONFIG.detailBoost, 0, 1);
      lum = clamp((lum - 0.45) * CONFIG.finalContrast + 0.5, 0, 1);

      // Keep pure dark pupils/mouth crevices cleanly dark for strong facial definition
      if (lum < 0.06) continue;

      let glyphCol;
      if (isClassic) {
        glyphCol = CLASSIC_COLS[Math.min(classicLen - 1, Math.floor(lum * classicLen))];
      } else if (lum < 0.34) {
        // Shadows & fine facial contours use crisp sparse density glyphs (., :, -, =)
        const sIdx = Math.min(shadowLen - 1, Math.max(1, Math.floor((lum / 0.34) * shadowLen)));
        glyphCol = SHADOW_COLS[sIdx];
      } else {
        // Midtones & bright facial planes spell AKSHITA·TANNU·BAUNI·PRIVACY
        const ch = WORD_STREAM[(rowWordOffset + x) % streamLen];
        glyphCol = CHAR_TO_COL.get(ch) ?? 0;
      }

      const px = offsetX + x * activeCharW + activeCharW * 0.5;
      const py = offsetY + y * activeCharH + activeCharH * 0.5;

      const waveOffset = Math.sin(x * 0.14) * 140 + Math.cos(x * 0.06) * 90;
      const scatterDelay = (Math.random() - 0.3) * 440;
      const revealAt = Math.max(0, ny * CONFIG.revealDuration + waveOffset + scatterDelay);

      const dropOffsetX = (Math.random() - 0.5) * 14;
      const dropOffsetY = 14 + Math.random() * 24;
      const speedRad = 0.0013 + Math.random() * 0.0020;

      const cellIdx = cells.length;
      gridIndex[i] = cellIdx;

      cells.push({
        px,
        py,
        x: px + dropOffsetX,
        y: py + dropOffsetY,
        vx: 0,
        vy: 0,
        dropOffsetX,
        dropOffsetY,
        baseLum: lum,
        glyphCol,
        revealAt,
        settleEnd: revealAt + CONFIG.settleDuration,
        phaseIdx: Math.random() * LUT_SIZE,
        speedLut: speedRad * radToLut,
        hoverGlow: 0,
        isMoving: false
      });
    }
  }

  startTime = performance.now();
  lastTime = startTime;
  updateControlsUI();
  triggerBirthdayDecode();

  if (animationId) cancelAnimationFrame(animationId);
  animationId = requestAnimationFrame(render);
}

function render(now) {
  if (state.noteOpen) {
    animationId = null;
    return;
  }

  const dt = Math.min((now - lastTime) / 1000, 0.05);
  lastTime = now;
  const elapsed = now - startTime;

  const vw = window.innerWidth;
  const vh = window.innerHeight;
  const eyeZoom = activeIsMobile ? CONFIG.mobileEyeZoomLevel : CONFIG.eyeZoomLevel;

  let targetCamX = vw * 0.5;
  let targetCamY = vh * 0.5;

  if (state.cinematicZoom && elapsed > CONFIG.eyePanDelay) {
    const panElapsed = (elapsed - CONFIG.eyePanDelay) / 1000;
    const u = (panElapsed % CONFIG.eyeCycleSec) / CONFIG.eyeCycleSec;

    const leftEyeX = portraitBounds.x + portraitBounds.w * CONFIG.eyeStartX;
    const leftEyeY = portraitBounds.y + portraitBounds.h * CONFIG.eyeStartY;
    const rightEyeX = portraitBounds.x + portraitBounds.w * CONFIG.eyeEndX;
    const rightEyeY = portraitBounds.y + portraitBounds.h * CONFIG.eyeEndY;

    if (u < 0.22) {
      const t = smoothstep(u / 0.22);
      state.targetZoom = 1 + (eyeZoom - 1) * t;
      targetCamX = vw * 0.5 + (leftEyeX - vw * 0.5) * t;
      targetCamY = vh * 0.5 + (leftEyeY - vh * 0.5) * t;
    } else if (u < 0.72) {
      const t = smoothstep((u - 0.22) / 0.50);
      state.targetZoom = eyeZoom + Math.sin(t * Math.PI) * 0.06;
      targetCamX = leftEyeX + (rightEyeX - leftEyeX) * t;
      targetCamY = leftEyeY + (rightEyeY - leftEyeY) * t;
    } else if (u < 0.90) {
      const t = smoothstep((u - 0.72) / 0.18);
      state.targetZoom = eyeZoom + (1 - eyeZoom) * t;
      targetCamX = rightEyeX + (vw * 0.5 - rightEyeX) * t;
      targetCamY = rightEyeY + (vh * 0.5 - rightEyeY) * t;
    } else {
      state.targetZoom = 1;
      targetCamX = vw * 0.5;
      targetCamY = vh * 0.5;
    }
  } else if (state.targetZoom > 1.01) {
    targetCamX = portraitBounds.x + portraitBounds.w * ((CONFIG.eyeStartX + CONFIG.eyeEndX) * 0.5);
    targetCamY = portraitBounds.y + portraitBounds.h * ((CONFIG.eyeStartY + CONFIG.eyeEndY) * 0.5);
  }

  const easeRate = Math.min(1, dt * 3.8);
  state.zoom += (state.targetZoom - state.zoom) * easeRate;
  camera.x += (targetCamX - camera.x) * easeRate;
  camera.y += (targetCamY - camera.y) * easeRate;

  // 1. LOCAL BOUNDING-BOX HOVER / TOUCH PHYSICS
  if (mouse.active && gridIndex) {
    const worldMouseX = (mouse.x - vw * 0.5) / state.zoom + camera.x;
    const worldMouseY = (mouse.y - vh * 0.5) / state.zoom + camera.y;
    const r = activeIsMobile ? CONFIG.mobileTouchRadius : CONFIG.mouseRadius;
    const rSq = r * r;
    const pad = r + 24;

    const minGx = Math.max(0, Math.floor((worldMouseX - pad - portraitBounds.x) / activeCharW));
    const maxGx = Math.min(gridCols - 1, Math.ceil((worldMouseX + pad - portraitBounds.x) / activeCharW));
    const minGy = Math.max(0, Math.floor((worldMouseY - pad - portraitBounds.y) / activeCharH));
    const maxGy = Math.min(gridRows - 1, Math.ceil((worldMouseY + pad - portraitBounds.y) / activeCharH));

    for (let gy = minGy; gy <= maxGy; gy++) {
      const rowOffset = gy * gridCols;
      for (let gx = minGx; gx <= maxGx; gx++) {
        const ci = gridIndex[rowOffset + gx];
        if (ci === -1) continue;

        const c = cells[ci];
        if (elapsed < c.settleEnd) continue;

        const dx = c.x - worldMouseX;
        const dy = c.y - worldMouseY;
        const distSq = dx * dx + dy * dy;

        if (distSq < rSq && distSq > 0.001) {
          const dist = Math.sqrt(distSq);
          const influence = 1 - dist / r;
          const push = influence * influence * CONFIG.mouseForce * dt;
          c.vx += (dx / dist) * push;
          c.vy += (dy / dist) * push;
          c.hoverGlow = influence * 0.45;

          if (!c.isMoving) {
            c.isMoving = true;
            movingCells.push(ci);
          }
        }
      }
    }
  }

  // 2. INTEGRATE ONLY CURRENTLY DISPLACED CELLS
  for (let m = movingCells.length - 1; m >= 0; m--) {
    const ci = movingCells[m];
    const c = cells[ci];

    const ax = (c.px - c.x) * CONFIG.springK - c.vx * CONFIG.damping;
    const ay = (c.py - c.y) * CONFIG.springK - c.vy * CONFIG.damping;
    c.vx += ax * dt;
    c.vy += ay * dt;
    c.x += c.vx * dt;
    c.y += c.vy * dt;
    c.hoverGlow *= 0.86;

    if (
      Math.abs(c.x - c.px) < 0.08 &&
      Math.abs(c.y - c.py) < 0.08 &&
      Math.abs(c.vx) < 0.08 &&
      Math.abs(c.vy) < 0.08 &&
      c.hoverGlow < 0.01
    ) {
      c.x = c.px;
      c.y = c.py;
      c.vx = 0;
      c.vy = 0;
      c.hoverGlow = 0;
      c.isMoving = false;
      movingCells[m] = movingCells[movingCells.length - 1];
      movingCells.pop();
    }
  }

  // 3. VIEWPORT-CULLED GLYPH ATLAS RENDER PASS
  const drawW = activeCharW * SPRITE_PAD;
  const drawH = activeCharH * SPRITE_PAD;
  const halfDrawW = drawW * 0.5;
  const halfDrawH = drawH * 0.5;

  const halfViewW = (vw * 0.5) / state.zoom + drawW * 2;
  const halfViewH = (vh * 0.5) / state.zoom + drawH * 2;
  const viewMinX = camera.x - halfViewW;
  const viewMaxX = camera.x + halfViewW;
  const viewMinY = camera.y - halfViewH;
  const viewMaxY = camera.y + halfViewH;

  const scanY = (((now * CONFIG.scanlineSpeed) % 1.35) - 0.175) * vh;
  const scanActive = state.scanlineEnabled;
  const scanWidth = CONFIG.scanlineWidth;
  const scanBoost = CONFIG.scanlineBoost;
  const shimmerAmt = CONFIG.shimmerIntensity;
  const settleDur = CONFIG.settleDuration;
  const maxLvl = SHADE_LEVELS - 1;
  const totalCols = ALL_CHARS.length;

  ctx.fillStyle = "#000";
  ctx.fillRect(0, 0, vw, vh);

  ctx.save();
  ctx.translate(vw * 0.5, vh * 0.5);
  ctx.scale(state.zoom, state.zoom);
  ctx.translate(-camera.x, -camera.y);

  for (let i = 0; i < cells.length; i++) {
    const c = cells[i];
    if (elapsed < c.revealAt) continue;

    let drawX = c.x;
    let drawY = c.y;
    let brightness = c.baseLum;
    let col = c.glyphCol;

    if (elapsed < c.settleEnd) {
      const t = (elapsed - c.revealAt) / settleDur;
      const inv = 1 - t;
      const ease = 1 - inv * inv * inv;

      drawX = c.px + c.dropOffsetX * (1 - ease);
      drawY = c.py + c.dropOffsetY * (1 - ease);
      c.x = drawX;
      c.y = drawY;

      brightness = c.baseLum * (0.35 + 0.65 * ease) + inv * 0.52;

      if (Math.random() > t * 0.82) {
        col = (Math.random() * totalCols) | 0;
      }
    } else {
      if (drawX < viewMinX || drawX > viewMaxX || drawY < viewMinY || drawY > viewMaxY) {
        continue;
      }

      const wave = SIN_LUT[(now * c.speedLut + c.phaseIdx) & LUT_MASK] * shimmerAmt;
      brightness = c.baseLum + wave * c.baseLum + c.hoverGlow;

      if (scanActive) {
        const dyScan = Math.abs(c.py - scanY);
        if (dyScan < scanWidth) {
          const band = 1 - dyScan / scanWidth;
          brightness += band * band * scanBoost;
        }
      }
    }

    if (brightness < 0.02) brightness = 0.02;
    else if (brightness > 1) brightness = 1;

    const lvl = (brightness * maxLvl + 0.5) | 0;
    ctx.drawImage(
      glyphAtlas,
      col * spriteW,
      lvl * spriteH,
      spriteW,
      spriteH,
      drawX - halfDrawW,
      drawY - halfDrawH,
      drawW,
      drawH
    );
  }

  ctx.restore();
  animationId = requestAnimationFrame(render);
}

function handleCommand(key) {
  if (!loadedImage) return;

  if (key === "escape" && state.noteOpen) {
    toggleNoteOverlay(false);
    return;
  }

  if (key === "n") {
    toggleNoteOverlay();
  } else if (key === "g" && !state.noteOpen) {
    window.location.href = "collage.html";
  } else if (key === " " && !state.noteOpen) {
    state.cinematicZoom = !state.cinematicZoom;
    if (!state.cinematicZoom) state.targetZoom = 1;
    updateControlsUI();
  } else if (key === "s") {
    state.scanlineEnabled = !state.scanlineEnabled;
    updateControlsUI();
  }
}

function loadImage(src) {
  const img = new Image();
  img.onload = () => {
    try {
      loadedImage = img;
      buildGrid(img);
    } catch (err) {
      showStatus(`Canvas blocked (${err.name}) — open with Live Server or drag & drop the photo here.`);
    }
  };
  img.onerror = () => {
    showStatus(`Could not find "${src}" — check the filename or drag & drop the photo here.`);
  };
  img.src = src;
}

window.addEventListener("keydown", (e) => {
  const key = e.key.toLowerCase();
  if (key === " ") e.preventDefault();
  handleCommand(key);
});

controlsBar.addEventListener("click", (e) => {
  const btn = e.target.closest(".cmd-btn");
  if (!btn) return;
  handleCommand(btn.dataset.key);
  btn.blur();
});

window.addEventListener("mousemove", (e) => {
  mouse.x = e.clientX;
  mouse.y = e.clientY;
  mouse.active = true;
});

window.addEventListener("mouseleave", () => {
  mouse.active = false;
});

window.addEventListener("touchstart", (e) => {
  if (e.touches.length > 0 && !e.target.closest("#controls-bar, #collage-link, #note-overlay")) {
    mouse.x = e.touches[0].clientX;
    mouse.y = e.touches[0].clientY;
    mouse.active = true;
  }
}, { passive: true });

window.addEventListener("touchmove", (e) => {
  if (e.touches.length > 0) {
    mouse.x = e.touches[0].clientX;
    mouse.y = e.touches[0].clientY;
    mouse.active = true;
  }
}, { passive: true });

window.addEventListener("touchend", () => {
  mouse.active = false;
});

window.addEventListener("touchcancel", () => {
  mouse.active = false;
});

window.addEventListener("wheel", (e) => {
  if (state.noteOpen) return;
  e.preventDefault();
  state.cinematicZoom = false;
  state.targetZoom = clamp(state.targetZoom - e.deltaY * 0.0012, 0.8, 2.8);
  updateControlsUI();
}, { passive: false });

window.addEventListener("resize", () => {
  if (!loadedImage) return;
  const vw = window.innerWidth;
  const vh = window.innerHeight;
  // Ignore minor mobile address-bar show/hide height shifts
  if (Math.abs(vw - lastViewportW) < 2 && Math.abs(vh - lastViewportH) < 120) return;
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(() => buildGrid(loadedImage), 160);
});

window.addEventListener("dragover", (e) => e.preventDefault());
window.addEventListener("drop", (e) => {
  e.preventDefault();
  const file = e.dataTransfer.files[0];
  if (file && file.type.startsWith("image/")) {
    const reader = new FileReader();
    reader.onload = (ev) => loadImage(ev.target.result);
    reader.readAsDataURL(file);
  }
});

loadImage(CONFIG.imageSrc);
