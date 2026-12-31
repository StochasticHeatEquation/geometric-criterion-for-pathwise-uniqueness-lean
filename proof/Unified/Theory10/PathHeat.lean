import Unified.Theory10.SourceDual
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Kernel.RadonNikodym

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10


abbrev Traj := C(ℝ≥0, ℝ)
abbrev Lag := ℝ × ℝ

def endpoint (q : Lag) (w : Traj) := q.2 + w q.1.toNNReal

def survives (V : Set ℝ) : Set (Lag × Traj) :=
  {z | ∀ t : Icc (0:ℝ≥0) 1, z.1.2 + z.2 (t.val * z.1.1.toNNReal) ∈ V}

theorem endpoint_meas : Measurable (Function.uncurry endpoint) := by
  have h : Continuous (Function.uncurry endpoint) := by unfold Function.uncurry endpoint; fun_prop
  exact h.measurable

theorem survives_open {V : Set ℝ} (hv : IsOpen V) : IsOpen (survives V) := by
  let g := fun z : (Lag × Traj) × Icc (0:ℝ≥0) 1 =>
    z.1.1.2 + z.1.2 (z.2.val * z.1.1.1.toNNReal)
  have hg : Continuous g := by unfold g; fun_prop
  have he : (survives V)ᶜ = Prod.fst '' (g ⁻¹' Vᶜ) := by
    ext z
    simp [survives,g]
  rw [← isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace _ (hv.isClosed_compl.preimage hg)

structure Window where
  V : Set ℝ
  opened : IsOpen V

def whole : Window := ⟨univ,isOpen_univ⟩
def interval (a b : ℝ) : Window := ⟨Ioo a b,isOpen_Ioo⟩

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]

def live (q : Lag) : Set Traj := Prod.mk q ⁻¹' survives V.V

theorem live_meas (q : Lag) : MeasurableSet (V.live q) :=
  measurable_prodMk_left (survives_open V.opened).measurableSet

theorem eval_meas (q : Lag) : Measurable (endpoint q) :=
  endpoint_meas.comp (measurable_prodMk_left (x := q))

def trans : Kernel Lag ℝ where
  toFun q := (W.restrict (V.live q)).map (endpoint q)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    let A := Function.uncurry endpoint ⁻¹' s ∩ survives V.V
    have hm : MeasurableSet A := (endpoint_meas hs).inter (survives_open V.opened).measurableSet
    convert (measurable_const (a := (1:ℝ≥0∞))).indicator hm |>.lintegral_prod_right' (ν := W) using 1
    funext q
    rw [Measure.map_apply (eval_meas q) hs,Measure.restrict_apply (eval_meas q hs)]
    change W (Prod.mk q ⁻¹' A) = ∫⁻ w, A.indicator (fun _ => (1:ℝ≥0∞)) (q,w) ∂W
    rw [← lintegral_indicator_one (measurable_prodMk_left hm)]
    exact lintegral_congr fun _ => rfl

theorem trans_eval (q : Lag) {s : Set ℝ} (hs : MeasurableSet s) :
    V.trans W q s = W (endpoint q ⁻¹' s ∩ V.live q) := by
  change ((W.restrict (V.live q)).map (endpoint q)) s = _
  rw [Measure.map_apply (eval_meas q) hs,Measure.restrict_apply (eval_meas q hs)]

instance finite_trans : IsFiniteKernel (V.trans W) := by
  refine ⟨1,by simp,fun q => ?_⟩
  rw [V.trans_eval W q MeasurableSet.univ]
  exact prob_le_one

theorem whole_eval (q : Lag) {s : Set ℝ} (hs : MeasurableSet s) :
    whole.trans W q s = W (endpoint q ⁻¹' s) := by
  rw [whole.trans_eval W q hs]
  simp [live,survives,whole]

theorem dominated (q : Lag) : V.trans W q ≤ whole.trans W q := by
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [V.trans_eval W q hs,whole_eval W q hs]
  exact measure_mono inter_subset_left

end Window
end Unified.Theory10
