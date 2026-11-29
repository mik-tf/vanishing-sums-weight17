import VanishingSums.T9c
import VSCert.W15.Keys
open VanishingSums VanishingSums.Search
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 1000

namespace VSCert.W15

theorem cov_0 : covChunk (unionAt KBs 0) 0 (some 932481069917728680531853184899808392301823818114063506136119128338691001029706399018949) Cw = true := by decide +kernel

end VSCert.W15
