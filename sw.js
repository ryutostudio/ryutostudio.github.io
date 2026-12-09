// Ryuto Studio: offline support for the game page.
// - The game page and its files: fetched from the network first (so a newly uploaded index.html shows as soon as the
//   phone is online); when offline, the copy saved last time is used.
// - The dot font (DotGothic16 from Google Fonts): saved at install and on first use, then served from the cache.
// Replacing index.html needs no change here.
const CACHE = 'ryuto-studio-v1';
const CORE = ['./', './index.html', './manifest.webmanifest', './icon-180.png', './icon-192.png', './icon-512.png'];
const FONT_CSS = 'https://fonts.googleapis.com/css2?family=DotGothic16&display=swap';

async function saveFont(cache) {
  try {
    const r = await fetch(FONT_CSS, { mode: 'cors' });
    if (!r.ok) return;
    const css = await r.clone().text();
    await cache.put(FONT_CSS, r);
    const urls = [...css.matchAll(/url\((https:[^)]+)\)/g)].map(m => m[1]);
    await Promise.all(urls.map(async u => { try { const f = await fetch(u, { mode: 'cors' }); if (f.ok) await cache.put(u, f); } catch (e) {} }));
  } catch (e) {}
}

self.addEventListener('install', e => {
  e.waitUntil(caches.open(CACHE).then(async c => { await c.addAll(CORE); await saveFont(c); }).then(() => self.skipWaiting()));
});

self.addEventListener('activate', e => {
  e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== CACHE).map(k => caches.delete(k)))).then(() => self.clients.claim()));
});

self.addEventListener('fetch', e => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin === location.origin) {
    e.respondWith((async () => {
      try {
        const res = await fetch(req, { cache: 'no-cache' });
        if (res.ok) { const c = await caches.open(CACHE); await c.put(req, res.clone()); }
        return res;
      } catch (err) {
        const hit = await caches.match(req, { ignoreSearch: true });
        return hit || (req.mode === 'navigate' ? caches.match('./index.html') : Response.error());
      }
    })());
  } else if (url.hostname === 'fonts.googleapis.com' || url.hostname === 'fonts.gstatic.com') {
    e.respondWith((async () => {
      const hit = await caches.match(req, { ignoreVary: true });
      if (hit) return hit;
      try { const res = await fetch(req); const c = await caches.open(CACHE); await c.put(req, res.clone()); return res; }
      catch (err) { return Response.error(); }
    })());
  }
});
