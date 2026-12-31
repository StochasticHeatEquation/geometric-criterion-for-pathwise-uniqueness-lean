import Unified.RenewWalshBase

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {τ : Ω → ℝ≥0} {s t : ℝ≥0} {A : Set Ω}

open Classical in
def delayedBlock (τ : Ω → ℝ≥0) (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell)
    (q : ℝ≥0) (ω : Ω) (x : ℝ) :=
  if ω ∈ A ∧ τ ω + s < q ∧ q ≤ τ ω + t then cell D q ω x else 0

open Classical in
private def start (τ : Ω → ℝ≥0) (s t : ℝ≥0) (A : Set Ω) (ω : Ω) :=
  if ω ∈ A then τ ω + s else τ ω + t

private theorem start_stop (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hst : s ≤ t) (hA : MeasurableSet[filtration hτ s] A) :
    IsStoppingTime F (fun ω => (start τ s t A ω : WithTop ℝ≥0)) := by
  intro u
  have he : {ω | (start τ s t A ω : WithTop ℝ≥0) ≤ ↑u} =
      (A ∩ {ω | ((τ ω+s : ℝ≥0) : WithTop ℝ≥0) ≤ ↑u}) ∪
      {ω | ((τ ω+t : ℝ≥0) : WithTop ℝ≥0) ≤ ↑u} := by
    ext ω
    have h := add_le_add_right hst (τ ω)
    by_cases hw : ω ∈ A
    · simp only [start,hw,ite_true,mem_ofPred_eq,mem_union,mem_inter_iff,WithTop.coe_le_coe,true_and]
      exact (or_iff_left_iff_imp.mpr (h.trans ·)).symm
    simp only [start, hw, ite_false, mem_ofPred_eq, mem_union, mem_inter_iff, false_and, false_or]
  rw [he]
  exact (((stopping hτ s).measurableSet _).mp hA).2 u |>.union (stopping hτ t u)

omit m in
private theorem delayed_def (τ : Ω → ℝ≥0) (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) :
    delayedBlock τ s t A D = stopField (fun ω => ((τ ω + t : ℝ≥0) : WithTop ℝ≥0))
      (after (start τ s t A) (cell D)) := by
  funext q ω x
  have : 0 ≤ τ ω+s := bot_le
  simp only [delayedBlock,stopField,after,start,WithTop.coe_le_coe]
  split_ifs <;> grind

theorem delayed_pred (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hst : s ≤ t) (hA : MeasurableSet[filtration hτ s] A) (D : SpatialCell) :
    PredictableField F (delayedBlock τ s t A D) := by
  rw [delayed_def]
  exact (after_pred (start_stop hτ hst hA) (hD F D)).stopField (stopping hτ t)

theorem delayed_local (P : Measure Ω) (τ : Ω → ℝ≥0) (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) :
    LocallySquareIntegrable P (delayedBlock τ s t A D) := by
  intro u
  filter_upwards [lD P D u] with ω hw
  refine (lt_of_le_of_lt (lintegral_mono fun x => lintegral_mono fun y => ?_) (lt_top_iff_ne_top.mpr hw)).ne
  unfold delayedBlock
  split <;> simp

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

theorem stopped_local (h : PredictableField F H) (hL : LocallySquareIntegrable P H)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {J : ℝ≥0 → Ω → ℝ → ℝ} (hj : PredictableField F J) (hl : LocallySquareIntegrable P J)
    (he : J = stopField (fun ω => (τ ω : WithTop ℝ≥0)) H) :
    ∀ᵐ ω ∂P, ∀ u, localIntegral W hj hl u ω = localIntegral W h hL (min u (τ ω)) ω := by
  subst J
  have hs (n : ℕ) := h.isStoppingTime_energyStop n
  have hf (n : ℕ) := h.memLp_energyStop (P:=P) n
  have hh (n : ℕ) : stopField (energyStop H n) (stopField (fun ω => (τ ω : WithTop ℝ≥0)) H) =
      stopField (fun ω => (τ ω : WithTop ℝ≥0)) (stopField (energyStop H n) H) := by
    funext q ω y
    unfold stopField
    split_ifs <;> rfl
  have hm (n : ℕ) : MemLp (zeroExtendField (stopField (energyStop H n)
      (stopField (fun ω => (τ ω : WithTop ℝ≥0)) H))) 2 (volume.prod (P.prod volume)) := by
    rw [hh]; exact stopField_memLp hτ (hf n)
  have hv := (localIntegral_spec W h hL).1
  have heq (u : ℝ≥0) : ∀ᵐ ω ∂P, localIntegral W hj hl u ω = localIntegral W h hL (min u (τ ω)) ω := by
    filter_upwards [(hL.isLocalizingSequence h).tendsto_top,
      ae_all_iff.mpr fun n => localIntegral_agrees_stop W hj hl (hs n) (hm n) u,
      ae_all_iff.mpr fun n => integralUpTo_stopped_ae W (h.stopField (hs n)) (hf n) hτ
        (hv.2 n) (stop_cont hv.1 _) u] with ω hw hu ht
    obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top u))).exists
    have eq : integralUpTo W (hj.stopField (hs n)) (hm n) u =
        integralUpTo W ((h.stopField (hs n)).stopField hτ) (stopField_memLp hτ (hf n)) u := by
      congr 1; exact hh n
    rw [hu n hn.le, eq, ht n]
    have hk : (↑(min u (τ ω)) : WithTop ℝ≥0) ≤ energyStop H n ω :=
      (WithTop.coe_le_coe.mpr (min_le_left ..)).trans hn.le
    simp only [stoppedProcess,← WithTop.coe_min]
    exact stoppedProcess_eq_of_le hk
  filter_upwards [ae_all_iff.mpr fun i => heq (denseSeq ℝ≥0 i)] with ω hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W hj hl).1.1 ω)
    ((hv.1 ω).comp (continuous_id.min continuous_const)) (funext hw))

theorem delayed_eq (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hst : s ≤ t) (hA : MeasurableSet[filtration hτ s] A) (D : SpatialCell) :
    ∀ᵐ ω ∂P, ∀ q ≥ τ ω + t, localIntegral W (delayed_pred hτ hst hA D)
        (delayed_local P τ s t A D) q ω = A.indicator (fun ω =>
      localIntegral W (hD F D) (lD P D) (τ ω + t) ω -
      localIntegral W (hD F D) (lD P D) (τ ω + s) ω) ω := by
  have hσ := start_stop hτ hst hA
  filter_upwards [stopped_local W (after_pred hσ (hD F D)) (after_local _ (lD P D))
    (stopping hτ t) (delayed_pred hτ hst hA D) (delayed_local P τ s t A D) (delayed_def ..),
    local_after W hσ (hD F D) (lD P D)] with ω hx hy q hq
  rw [hx, min_eq_right hq,hy]
  by_cases hw : ω ∈ A
  · simp [start,hw,min_eq_right (add_le_add_right hst (τ ω))]
  simp [start,hw]
end Unified.Shift
