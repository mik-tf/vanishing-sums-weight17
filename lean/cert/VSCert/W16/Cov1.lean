import VanishingSums.T9c
import VSCert.W16.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W16

theorem cov_1 : covChunk (unionAt KBs 1) 521481210229890174734631179902317170373240840396645010364222947372001844208873600744852792370 (some 521481210518126071370197689552583989881428900273272896194983273356407294189141352404507614407) Cw = true := by decide +kernel

end VSCert.W16
