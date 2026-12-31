import Unified.Joint104.AllVisits
import Unified.Joint104.IntervalAt
import Unified.Joint104.SupportedAngles

namespace L18Link19
open Joint104 Theory01 Theory01.Framing Theory01.Usage
set_option maxRecDepth 65536

structure Evidence : Prop where
  decoded : Certified payload
  dimensions : payload.bands.length = 67 ∧ payload.data.length = 35 ∧
    ∀ d ∈ payload.data, d.panels.length = 56
  matrices : ∀ k < 67, ∃ m, payload.bands[k]? = some m ∧ m.Valid ∧ m.rows.length = extra k
  streams : ∀ d ∈ payload.data, Dual.Stream d
  residuals : ∀ d ∈ payload.data, ∀ i v, (Dual.visits d)[i]? = some v → v.event.tag = 8 →
    ∃ program drop r m,
      Dual.before (Dual.base d.box) d ((Dual.visits d).take i) (Dual.script (Dual.leaves d.box)) none =
        some (program,some (drop,r)) ∧ Dual.Strict r ∧
      payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
      (∀ w ∈ v.event.pairs, Dual.VerifiedWeight d m w) ∧
      Dual.Difference d m drop r v.event.pairs = Dual.residual d m drop r v.event.pairs ∧
      Literal.Affine (Dual.bandInterval v.event.arg m) (Dual.residual d m drop r v.event.pairs) ∧
      Dual.Throughout m (Dual.residual d m drop r v.event.pairs) ∧
      Dual.OverInterval m (Dual.residual d m drop r v.event.pairs)


end L18Link19
