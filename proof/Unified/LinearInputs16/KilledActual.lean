import Unified.LinearUnique16.State
import Unified.Theory10.Occupation

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
  (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

/-- The row identity is exactly the repository path density, not a supplied kernel. -/
theorem path_row_eq (t : ℝ≥0) (x : ℝ) (p : Plane) :
    (V.pathDensity W bm).k t (0,x) p =
      if (0 : ℝ) < p.1 ∧ p.1 < (t : ℝ) then V.density W (p.1,x) p.2 else 0 := by
  simp [Window.pathDensity,Window.slab,Window.lag]

def pathRows : Rows (V.pathDensity W bm).heat :=
  killedRows (V.pathDensity W bm) (V.density W) (V.density_meas W) (path_row_eq V W bm)

theorem pathRows_dom : Unique.KernelDom (pathRows V W bm) :=
  Unique.killed_dom (V.pathDensity W bm) (V.density W) (V.density_meas W)
    (path_row_eq V W bm) (V.density_nonneg W) (V.density_le W)

/-- At every positive lag the row gives the actual killed transition measure
from the starting point y; the statement is not merely an ae identity in y. -/
theorem pathRows_transition (t s : ℝ≥0) (y : ℝ) (hs : s < t) :
    volume.withDensity (fun z => ‖(pathRows V W bm).kernel (t,y) (s,z)‖ₑ) =
      V.trans W ((t:ℝ)-s,y) := by
  have hs' : (s:ℝ) < t := NNReal.coe_lt_coe.mpr hs
  have e : (fun z => ‖(pathRows V W bm).kernel (t,y) (s,z)‖ₑ) =
      fun z => ‖V.density W ((t:ℝ)-s,y) z‖ₑ := by
    funext z
    simp [pathRows,killedRows,hs']
  rw [e]
  exact V.density_law W bm ((t:ℝ)-s,y) (sub_pos.mpr hs')

/-- Every deterministic starting point, including atoms, reads the true
killed transition against a measurable test. The zero-lag rule is the
original identity S₀, retained by propTest. -/
theorem pathRows_test (D : Set ℝ) (hD : MeasurableSet D) (f : ℝ → ℝ)
    (t s : ℝ≥0) (y : ℝ) (hs : s < t) :
    Unique.propTest D (pathRows V W bm) f t s y =
      ∫ z in D, f z ∂(V.trans W ((t:ℝ)-s,y)) := by
  have hs' : (s:ℝ) < t := NNReal.coe_lt_coe.mpr hs
  rw [Unique.propTest,if_neg hs.ne,if_pos hs,← pathRows_transition V W bm t s y hs]
  let g := fun z => ‖(pathRows V W bm).kernel (t,y) (s,z)‖ₑ
  have hpair : Measurable (fun z : ℝ => (((t : ℝ),y),((s : ℝ),z))) := by
    fun_prop
  have hg : Measurable g := ((pathRows V W bm).meas.comp hpair).eNorm
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hg.aemeasurable
    (ae_of_all _ fun _ => eNorm_lt_top) f hD]
  apply integral_congr_ae
  filter_upwards with z
  have hn : 0 ≤ (pathRows V W bm).kernel (t,y) (s,z) := by
    simpa [pathRows,killedRows,hs'] using V.density_nonneg W ((t:ℝ)-s,y) z
  simp [g,Real.eNorm_eq_ofReal_abs,abs_of_nonneg hn,ENNReal.toReal_ofReal hn,smul_eq_mul]

end Unified.LinearInputs16

#check @Unified.LinearInputs16.path_row_eq
#print axioms Unified.LinearInputs16.path_row_eq
#check @Unified.LinearInputs16.pathRows
#print axioms Unified.LinearInputs16.pathRows
#check @Unified.LinearInputs16.pathRows_dom
#print axioms Unified.LinearInputs16.pathRows_dom
#check @Unified.LinearInputs16.pathRows_transition
#print axioms Unified.LinearInputs16.pathRows_transition
#check @Unified.LinearInputs16.pathRows_test
#print axioms Unified.LinearInputs16.pathRows_test
