import Unified.Local16.SharpWeightedPulled14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05
variable {r s δ : ℝ≥0} {D : ℝ}
set_option maxHeartbeats 300000 in
theorem aux_time : Measurable (time r s) := measurable_const.add (measurable_const.mul measurable_id)
set_option maxHeartbeats 300000 in
theorem aux_space : Measurable (space s) := measurable_const.mul measurable_id
set_option maxHeartbeats 300000 in
theorem aux_atom : Measurable (fun z : ℝ≥0 × ℝ =>
    atom r (time r s δ) (time r s z.1) (space s z.2)) := by
  have hmap : Measurable (fun z : ℝ≥0 × ℝ => (time r s z.1,space s z.2)) :=
    (aux_time.comp measurable_fst).prodMk (aux_space.comp measurable_snd)
  have h0 := (Conv.measurable_atom (time r s δ)).comp hmap
  exact (project_cont r (time r s δ)).measurable.comp h0
set_option maxHeartbeats 300000 in
theorem aux_coeff (k : ℝ) : Measurable (fun z : ℝ≥0 × ℝ =>
    Real.sqrt (s:ℝ)/(scale s k * exactWeight D (z.1,z.2))) :=
  measurable_const.div (measurable_const.mul ((exactWeight_meas D).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd)))
set_option maxHeartbeats 300000 in
theorem aux_A (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (k : ℝ) :
    Measurable (fun z : ℝ≥0 × ℝ =>
      physicalOp r hs hD k (atom r (time r s δ) (time r s z.1) (space s z.2))) := by
  exact (physicalOp r hs hD k).continuous.measurable.comp aux_atom
set_option maxHeartbeats 300000 in
theorem kernelC_meas (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (k : ℝ) :
    Measurable (fun z : ℝ≥0 × ℝ => kernelC r hs hD k z.1 z.2) := by
  change Measurable (fun z : ℝ≥0 × ℝ => if z.1 ≤ δ then
    (Real.sqrt (s:ℝ)/(scale s k * exactWeight D (z.1,z.2))) •
      physicalOp r hs hD k (atom r (time r s δ) (time r s z.1) (space s z.2)) else 0)
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((aux_coeff (D:=D) k).smul (aux_A hs hD k)) measurable_const

open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {τ : Ω → ℝ≥0} {c : Scheme a}

theorem segmentG_pred (hx : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω : WithTop ℝ≥0))) :
    Tail.Pred (segment F r s) (segmentG r hs hD c γ X u τ) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := (segment F r s).predictable
  have hd : 0 < D := by linarith [show (0:ℝ) ≤ δ from δ.coe_nonneg]
  have hp := test_pred hx hu hs c γ hd hτ
  have he : (fun z : (ℝ≥0 × Ω) × ℝ => segmentG r hs hD c γ X u τ z.1.1 z.1.2 z.2) =
      (fun z : (ℝ≥0 × Ω) × ℝ => test hs c γ D X u r τ z.1.1 z.1.2 z.2 •
        kernelC r hs hD (k a γ) z.1.1 z.2) := by
    funext z
    unfold segmentG test exactWeight
    by_cases hz : 0 < z.1.1 ∧ z.1.1 ≤ τ z.1.2 <;> simp [hz,heatKernel_neg]
  change Measurable (fun z : (ℝ≥0 × Ω) × ℝ => test hs c γ D X u r τ z.1.1 z.1.2 z.2) at hp
  change Measurable (fun z : (ℝ≥0 × Ω) × ℝ => segmentG r hs hD c γ X u τ z.1.1 z.1.2 z.2)
  rw [he]
  exact hp.smul ((kernelC_meas r hs hD (k a γ)).comp
    ((SheTheorem.Picard.predictable_time (F:=segment F r s)).comp measurable_fst |>.prodMk measurable_snd))

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.kernelC_meas
#print axioms SHEG14.SharpWeighted.segmentG_pred
