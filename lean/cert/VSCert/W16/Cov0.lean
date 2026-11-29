import VanishingSums.T9c
import VSCert.W16.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W16

theorem cov_0 : covChunk (unionAt KBs 0) 0 (some 521481210229890174734631179902317170373240840396645010364222947372001844208873600744852792370) Cw = true := by decide +kernel

end VSCert.W16
