// Ryuto Studio: no service worker runs at the top of this site.
// This one only removes an earlier one from this address: it deletes what that one saved,
// takes itself away, and reloads the open pages from the network.
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => {
  e.waitUntil((async () => {
    await caches.delete('ryuto-studio-v1');
    await self.registration.unregister();
    for (const c of await self.clients.matchAll({ type: 'window' })) c.navigate(c.url).catch(() => {});
  })());
});
