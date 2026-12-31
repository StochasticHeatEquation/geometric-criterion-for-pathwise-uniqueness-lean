import Unified.Joint104.PreBatch0
import Unified.Joint104.PreBatch19
import Unified.Joint104.PreBatch38
import Unified.Joint104.PreBatch57
import Unified.Joint104.PreBatch76
import Unified.Joint104.PreBatch95
import Unified.Joint104.PreBatch114
import Unified.Joint104.PreBatch133
import Unified.Joint104.PreBatch152
import Unified.Joint104.PreBatch171
import Unified.Joint104.PreBatch190
import Unified.Joint104.PreBatch209
import Unified.Joint104.PreBatch228
import Unified.Joint104.PreBatch247
import Unified.Joint104.PreBatch266
import Unified.Joint104.PreBatch285
import Unified.Joint104.PreBatch304
import Unified.Joint104.PreBatch323
import Unified.Joint104.PreBatch342
import Unified.Joint104.PreBatch361
import Unified.Joint104.PreBatch380
import Unified.Joint104.PreBatch399
import Unified.Joint104.PreBatch418
import Unified.Joint104.PreBatch437
import Unified.Joint104.PreBatch456
import Unified.Joint104.PreBatch475
import Unified.Joint104.PreBatch494
import Unified.Joint104.PreBatch513
import Unified.Joint104.PreBatch532
import Unified.Joint104.PreBatch551
import Unified.Joint104.PreBatch570
import Unified.Joint104.PreBatch589
import Unified.Joint104.PreBatch608
import Unified.Joint104.PreBatch627
import Unified.Joint104.PreBatch646
import Unified.Joint104.PreBatch665
import Unified.Joint104.PreBatch684
import Unified.Joint104.PreBatch703
import Unified.Joint104.PreBatch722
import Unified.Joint104.PreBatch741
import Unified.Joint104.PreBatch760
import Unified.Joint104.PreBatch779
import Unified.Joint104.PreBatch798
import Unified.Joint104.PreBatch817
import Unified.Joint104.PreBatch836
import Unified.Joint104.PreBatch855
import Unified.Joint104.PreBatch874
import Unified.Joint104.PreBatch893
import Unified.Joint104.PreBatch912
import Unified.Joint104.PreBatch931
import Unified.Joint104.PreBatch950
import Unified.Joint104.PreBatch969
import Unified.Joint104.PreBatch988
import Unified.Joint104.PreBatch1007
import Unified.Joint104.PreBatch1026
import Unified.Joint104.PreBatch1045
import Unified.Joint104.PreBatch1064
import Unified.Joint104.PreBatch1083
import Unified.Joint104.PreBatch1102
import Unified.Joint104.PreBatch1121
import Unified.Joint104.PreBatch1140
import Unified.Joint104.PreBatch1159
import Unified.Joint104.PreBatch1178
import Unified.Joint104.PreBatch1197
import Unified.Joint104.PreBatch1216
import Unified.Joint104.PreBatch1235
import Unified.Joint104.PreBatch1254
import Unified.Joint104.PreBatch1273
import Unified.Joint104.PreBatch1292
import Unified.Joint104.PreBatch1311
import Unified.Joint104.PreBatch1330
import Unified.Joint104.PreBatch1349
import Unified.Joint104.PreBatch1368
import Unified.Joint104.PreBatch1387
import Unified.Joint104.PreBatch1406
import Unified.Joint104.PreBatch1425
import Unified.Joint104.PreBatch1444
import Unified.Joint104.PreBatch1463
import Unified.Joint104.PreBatch1482
import Unified.Joint104.PreBatch1501
import Unified.Joint104.PreBatch1520
import Unified.Joint104.PreBatch1539
import Unified.Joint104.PreBatch1558
import Unified.Joint104.PreBatch1577
import Unified.Joint104.PreBatch1596
import Unified.Joint104.PreBatch1615
import Unified.Joint104.PreBatch1634
import Unified.Joint104.PreBatch1653
import Unified.Joint104.PreBatch1672
import Unified.Joint104.PreBatch1691

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem EveryPre (i : Nat) (h : 0 ≤ i) (u : i < 1710) : ∀ j < 247, PreWeight i j := by
  by_cases a0 : i < 19
  · exact PreBatch0 i (by omega) (by omega)
  by_cases a19 : i < 38
  · exact PreBatch19 i (by omega) (by omega)
  by_cases a38 : i < 57
  · exact PreBatch38 i (by omega) (by omega)
  by_cases a57 : i < 76
  · exact PreBatch57 i (by omega) (by omega)
  by_cases a76 : i < 95
  · exact PreBatch76 i (by omega) (by omega)
  by_cases a95 : i < 114
  · exact PreBatch95 i (by omega) (by omega)
  by_cases a114 : i < 133
  · exact PreBatch114 i (by omega) (by omega)
  by_cases a133 : i < 152
  · exact PreBatch133 i (by omega) (by omega)
  by_cases a152 : i < 171
  · exact PreBatch152 i (by omega) (by omega)
  by_cases a171 : i < 190
  · exact PreBatch171 i (by omega) (by omega)
  by_cases a190 : i < 209
  · exact PreBatch190 i (by omega) (by omega)
  by_cases a209 : i < 228
  · exact PreBatch209 i (by omega) (by omega)
  by_cases a228 : i < 247
  · exact PreBatch228 i (by omega) (by omega)
  by_cases a247 : i < 266
  · exact PreBatch247 i (by omega) (by omega)
  by_cases a266 : i < 285
  · exact PreBatch266 i (by omega) (by omega)
  by_cases a285 : i < 304
  · exact PreBatch285 i (by omega) (by omega)
  by_cases a304 : i < 323
  · exact PreBatch304 i (by omega) (by omega)
  by_cases a323 : i < 342
  · exact PreBatch323 i (by omega) (by omega)
  by_cases a342 : i < 361
  · exact PreBatch342 i (by omega) (by omega)
  by_cases a361 : i < 380
  · exact PreBatch361 i (by omega) (by omega)
  by_cases a380 : i < 399
  · exact PreBatch380 i (by omega) (by omega)
  by_cases a399 : i < 418
  · exact PreBatch399 i (by omega) (by omega)
  by_cases a418 : i < 437
  · exact PreBatch418 i (by omega) (by omega)
  by_cases a437 : i < 456
  · exact PreBatch437 i (by omega) (by omega)
  by_cases a456 : i < 475
  · exact PreBatch456 i (by omega) (by omega)
  by_cases a475 : i < 494
  · exact PreBatch475 i (by omega) (by omega)
  by_cases a494 : i < 513
  · exact PreBatch494 i (by omega) (by omega)
  by_cases a513 : i < 532
  · exact PreBatch513 i (by omega) (by omega)
  by_cases a532 : i < 551
  · exact PreBatch532 i (by omega) (by omega)
  by_cases a551 : i < 570
  · exact PreBatch551 i (by omega) (by omega)
  by_cases a570 : i < 589
  · exact PreBatch570 i (by omega) (by omega)
  by_cases a589 : i < 608
  · exact PreBatch589 i (by omega) (by omega)
  by_cases a608 : i < 627
  · exact PreBatch608 i (by omega) (by omega)
  by_cases a627 : i < 646
  · exact PreBatch627 i (by omega) (by omega)
  by_cases a646 : i < 665
  · exact PreBatch646 i (by omega) (by omega)
  by_cases a665 : i < 684
  · exact PreBatch665 i (by omega) (by omega)
  by_cases a684 : i < 703
  · exact PreBatch684 i (by omega) (by omega)
  by_cases a703 : i < 722
  · exact PreBatch703 i (by omega) (by omega)
  by_cases a722 : i < 741
  · exact PreBatch722 i (by omega) (by omega)
  by_cases a741 : i < 760
  · exact PreBatch741 i (by omega) (by omega)
  by_cases a760 : i < 779
  · exact PreBatch760 i (by omega) (by omega)
  by_cases a779 : i < 798
  · exact PreBatch779 i (by omega) (by omega)
  by_cases a798 : i < 817
  · exact PreBatch798 i (by omega) (by omega)
  by_cases a817 : i < 836
  · exact PreBatch817 i (by omega) (by omega)
  by_cases a836 : i < 855
  · exact PreBatch836 i (by omega) (by omega)
  by_cases a855 : i < 874
  · exact PreBatch855 i (by omega) (by omega)
  by_cases a874 : i < 893
  · exact PreBatch874 i (by omega) (by omega)
  by_cases a893 : i < 912
  · exact PreBatch893 i (by omega) (by omega)
  by_cases a912 : i < 931
  · exact PreBatch912 i (by omega) (by omega)
  by_cases a931 : i < 950
  · exact PreBatch931 i (by omega) (by omega)
  by_cases a950 : i < 969
  · exact PreBatch950 i (by omega) (by omega)
  by_cases a969 : i < 988
  · exact PreBatch969 i (by omega) (by omega)
  by_cases a988 : i < 1007
  · exact PreBatch988 i (by omega) (by omega)
  by_cases a1007 : i < 1026
  · exact PreBatch1007 i (by omega) (by omega)
  by_cases a1026 : i < 1045
  · exact PreBatch1026 i (by omega) (by omega)
  by_cases a1045 : i < 1064
  · exact PreBatch1045 i (by omega) (by omega)
  by_cases a1064 : i < 1083
  · exact PreBatch1064 i (by omega) (by omega)
  by_cases a1083 : i < 1102
  · exact PreBatch1083 i (by omega) (by omega)
  by_cases a1102 : i < 1121
  · exact PreBatch1102 i (by omega) (by omega)
  by_cases a1121 : i < 1140
  · exact PreBatch1121 i (by omega) (by omega)
  by_cases a1140 : i < 1159
  · exact PreBatch1140 i (by omega) (by omega)
  by_cases a1159 : i < 1178
  · exact PreBatch1159 i (by omega) (by omega)
  by_cases a1178 : i < 1197
  · exact PreBatch1178 i (by omega) (by omega)
  by_cases a1197 : i < 1216
  · exact PreBatch1197 i (by omega) (by omega)
  by_cases a1216 : i < 1235
  · exact PreBatch1216 i (by omega) (by omega)
  by_cases a1235 : i < 1254
  · exact PreBatch1235 i (by omega) (by omega)
  by_cases a1254 : i < 1273
  · exact PreBatch1254 i (by omega) (by omega)
  by_cases a1273 : i < 1292
  · exact PreBatch1273 i (by omega) (by omega)
  by_cases a1292 : i < 1311
  · exact PreBatch1292 i (by omega) (by omega)
  by_cases a1311 : i < 1330
  · exact PreBatch1311 i (by omega) (by omega)
  by_cases a1330 : i < 1349
  · exact PreBatch1330 i (by omega) (by omega)
  by_cases a1349 : i < 1368
  · exact PreBatch1349 i (by omega) (by omega)
  by_cases a1368 : i < 1387
  · exact PreBatch1368 i (by omega) (by omega)
  by_cases a1387 : i < 1406
  · exact PreBatch1387 i (by omega) (by omega)
  by_cases a1406 : i < 1425
  · exact PreBatch1406 i (by omega) (by omega)
  by_cases a1425 : i < 1444
  · exact PreBatch1425 i (by omega) (by omega)
  by_cases a1444 : i < 1463
  · exact PreBatch1444 i (by omega) (by omega)
  by_cases a1463 : i < 1482
  · exact PreBatch1463 i (by omega) (by omega)
  by_cases a1482 : i < 1501
  · exact PreBatch1482 i (by omega) (by omega)
  by_cases a1501 : i < 1520
  · exact PreBatch1501 i (by omega) (by omega)
  by_cases a1520 : i < 1539
  · exact PreBatch1520 i (by omega) (by omega)
  by_cases a1539 : i < 1558
  · exact PreBatch1539 i (by omega) (by omega)
  by_cases a1558 : i < 1577
  · exact PreBatch1558 i (by omega) (by omega)
  by_cases a1577 : i < 1596
  · exact PreBatch1577 i (by omega) (by omega)
  by_cases a1596 : i < 1615
  · exact PreBatch1596 i (by omega) (by omega)
  by_cases a1615 : i < 1634
  · exact PreBatch1615 i (by omega) (by omega)
  by_cases a1634 : i < 1653
  · exact PreBatch1634 i (by omega) (by omega)
  by_cases a1653 : i < 1672
  · exact PreBatch1653 i (by omega) (by omega)
  by_cases a1672 : i < 1691
  · exact PreBatch1672 i (by omega) (by omega)
  by_cases a1691 : i < 1710
  · exact PreBatch1691 i (by omega) (by omega)
  omega
#print axioms EveryPre
end Joint104.Literal.Upstream
