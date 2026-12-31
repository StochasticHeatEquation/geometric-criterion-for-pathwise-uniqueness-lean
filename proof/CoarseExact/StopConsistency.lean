import CoarseExact.Compensated
import DotL11PhysicalTilt

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt

variable {Ω : Type*} {α γ K e R δ : ℝ} {T : ℝ≥0}
    {r : Regularization α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {τ : Ω → ℝ≥0}

theorem stoppedRate_indicator {s : ℝ} (hs : δ ≤ s) (ω : Ω) :
    stoppedRate r γ K e R δ T X a τ s ω =
      (Ici ((T:ℝ)+δ-τ ω)).indicator
        (fun v => stoppedRate r γ K e R δ T X a (fun _ => T) v ω) s := by
  let b := (T:ℝ)+δ
  let t := clock b s
  have ht : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by
    unfold b
    linarith)
  have he : t ≤ τ ω ↔ b-(τ ω:ℝ) ≤ s := by
    unfold t clock
    rw [Real.toNNReal_le_iff_le_coe]
    constructor <;> intro h <;> linarith
  by_cases h : t ≤ τ ω
  · rw [indicator_of_mem (show s ∈ Ici (b-(τ ω:ℝ)) from he.mp h)]
    unfold stoppedRate Unified.Laplace30.Coarse.stoppedValue
    dsimp only
    change (if t ≤ τ ω then _ else _) = if t ≤ T then _ else _
    rw [if_pos h,if_pos ht]
    rw [show ((T:ℝ)+δ-s).toNNReal = t from rfl,min_eq_left h,min_eq_left ht]
  · rw [indicator_of_notMem (show s ∉ Ici (b-(τ ω:ℝ)) from fun he' => h (he.mpr he'))]
    unfold stoppedRate
    dsimp only
    exact if_neg h

theorem stopped_primitive_eq {s : ℝ} (hs : δ ≤ s) (ω : Ω) :
    primitive ((T:ℝ)+δ) (stoppedRate r γ K e R δ T X a τ) s ω =
      primitive ((T:ℝ)+δ) (stoppedRate r γ K e R δ T X a (fun _ => T))
        (max s ((T:ℝ)+δ-τ ω)) ω := by
  let b := (T:ℝ)+δ
  let q := b-(τ ω:ℝ)
  let f := fun v => stoppedRate r γ K e R δ T X a (fun _ => T) v ω
  have he : (∫ v in Ioc s b, stoppedRate r γ K e R δ T X a τ v ω) =
      ∫ v in Ioc s b, (Ioi q).indicator f v := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ v : ℝ, v ≠ q by simp [ae_iff])] with v hv hn
    rw [stoppedRate_indicator (hs.trans hv.1.le)]
    change (Ici q).indicator f v = (Ioi q).indicator f v
    by_cases h : q < v
    · rw [indicator_of_mem (show v ∈ Ici q from h.le),indicator_of_mem (show v ∈ Ioi q from h)]
    · have h' : ¬ q ≤ v := fun hh => h (lt_of_le_of_ne hh hn.symm)
      rw [indicator_of_notMem (show v ∉ Ici q from h'),indicator_of_notMem (show v ∉ Ioi q from h)]
  unfold primitive
  rw [he,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi]

/-- One ordinary compensated path, stopped using the same physical cut,
is exactly the compensated stopped exponential proved to be a martingale. -/
theorem compensated_stop_consistency (t : ℝ≥0) (ω : Ω) (hτ : τ ω ≤ T) :
    compensatedValue ((T:ℝ)+δ) (Unified.Laplace30.Coarse.stoppedValue K e R δ T X τ)
      (stoppedRate r γ K e R δ T X a τ) ((T:ℝ)+δ-min t T) ω =
    compensatedValue ((T:ℝ)+δ) (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (fun _ => T))
      (stoppedRate r γ K e R δ T X a (fun _ => T)) ((T:ℝ)+δ-min t (τ ω)) ω := by
  let b := (T:ℝ)+δ
  let t' := min t T
  let t'' := min t (τ ω)
  have ht : t' ≤ T := min_le_right ..
  have ht' : t'' ≤ T := (min_le_right ..).trans hτ
  have he : min t' (τ ω) = t'' := by
    dsimp [t',t'']
    rw [min_assoc,min_eq_right hτ]
  have hs : δ ≤ b-t' := by
    have ht₀ : (t':ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
    unfold b
    linarith
  have hmax : max (b-(t':ℝ)) (b-(τ ω:ℝ)) = b-(t'':ℝ) := by
    rw [← he]
    rcases le_total t' (τ ω) with h|h
    · rw [min_eq_left h, max_eq_left (sub_le_sub_left (NNReal.coe_le_coe.mpr h) b)]
    · rw [min_eq_right h, max_eq_right (sub_le_sub_left (NNReal.coe_le_coe.mpr h) b)]
  have hv : Unified.Laplace30.Coarse.stoppedValue K e R δ T X τ (b-t') ω =
      Unified.Laplace30.Coarse.stoppedValue K e R δ T X (fun _ => T) (b-t'') ω := by
    unfold Unified.Laplace30.Coarse.stoppedValue
    change payoff (V K e R (b-min (clock b (b-t')) (τ ω))) (X (min (clock b (b-t')) (τ ω)) ω) =
      payoff (V K e R (b-min (clock b (b-t'')) T)) (X (min (clock b (b-t'')) T) ω)
    simp only [clock,sub_sub_cancel,Real.toNNReal_coe,he,min_eq_left ht']
  change compensatedValue b (Unified.Laplace30.Coarse.stoppedValue K e R δ T X τ)
    (stoppedRate r γ K e R δ T X a τ) (b-t') ω = _
  unfold compensatedValue
  rw [hv,stopped_primitive_eq hs,hmax]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.stoppedRate_indicator
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.stopped_primitive_eq
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.compensated_stop_consistency
