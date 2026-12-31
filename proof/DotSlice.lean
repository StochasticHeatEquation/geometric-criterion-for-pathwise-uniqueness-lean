import DotRecovery
import G23FixedProjection
import Unified.Local16.RegBoundsActual
import SHEUnified.R2B.TerminalMeasureLimit

/-! Testing a terminal slice. Every test is compared at a deterministic
integer horizon above its time. This includes the constant one. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}
open Unified.Mild
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (realRead L1Read LocalField Averaged Tests second flat flat_good
  realized_tests realized_white stable_limit_ramps gaussian_recovery stable_recovery
  rampAt ramp_agrees ramp_good horizon_ibp residual_int residual_cont)
open scoped BoundedContinuousFunction CompactlySupported

variable [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {U : ∀ n, Fin m → Paths.Field (Ωn n)} {V : Fin m → Paths.Field Ω}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    [F₀.IsComplete P] [F₀.IsRightContinuous] {γ : ℝ}
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)

abbrev State := FiniteMeasure ℝ

def discrepancy (μ : State) (Z : Paths.Process Ω) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) (ω : Ω) :=
  Gaussian.pair (Z t ω) f - Gaussian.pair μ (heat f t)

structure Slice (r : Parameters) (s : Scheme r.a) (ρ : ErrorRate) (P : Measure Ω)
    (X : Ω → Observed slabs m) (i : Fin m) (μ : State) (Z : Paths.Process Ω) : Prop where
  meas : ∀ t, Measurable (Z t)
  error : ∀ (t : ℝ≥0), 0 < t → ∀ f, SHEUnified.R2B.Test f →
    ∀ T : ℕ, t ≤ ↑(T+1 : ℕ) → ∀ ε : ℝ, 0 < ε → ∀ η d : ℝ≥0∞,
    d ≤ 1 → ρ ε d ≤ η → Risk P r.a (T+1) gridIndex (fun ω => r.append s (X ω))
      (packed r) (onClass r T i (backward t t f)) (discrepancy μ Z t f) ε η d

variable {μ : State} {Z : Paths.Process Ω} {i : Fin m}
    {ρ : ErrorRate} {s : Scheme r.a} {H : Noise Ω}

theorem Tested.slice (h : Tested r s ρ P L i H)
    (hm : ∀ t, Measurable (Z t))
    (he : ∀ (t : ℝ≥0), 0 < t → ∀ f, SHEUnified.R2B.Test f →
      ∀ T : ℕ, t ≤ ↑(T+1 : ℕ) → discrepancy μ Z t f =ᵐ[P] H (↑(T+1 : ℕ)) (backward t t f)) :
    Slice r s ρ P L i μ Z := by
  refine ⟨hm,?_⟩
  intro t ht f hf T hT ε hε η d hd hb K j hbad
  refine le_trans (measure_mono_ae ?_) (h.error T _ (backward_good t t f) ε hε η d hd hb K j hbad)
  filter_upwards [he t ht f hf T hT] with ω hw
  simp only [hw,imp_self]

theorem white_slice (ok : RootAux.Admissible 2 γ) (c : Scheme 2)
    {W : WhiteNoise P F₀} (hl : Realized P F₀ L V)
    (ha : (fun ω => (L ω).2) =ᵐ[P] packWhite ∘ whiteSheet W)
    (eq : ClockRoot.WhiteEquation W c γ μ Z (V i)) :
    Slice (config ok) c whiteModulus P L i μ Z := by
  have hp : WhitePath W c γ μ Z (V i) :=
    ⟨⟨ok.power,ok.sub⟩,eq.choose,eq.choose_spec⟩
  obtain ⟨w,_⟩ := realized_white W c ok.power ok.sub (hl.pred i) (hl.localField i)
  refine (tested_white ok c hl ha w).slice (fun t => (eq.choose.adapted t).mono
    (F₀.le _) le_rfl) ?_
  intro t ht f hf T hT
  obtain ⟨p,j,hj⟩ := (white_regularized_bounds hp le_rfl).2 t ht f hf
  have hg := backward_good t t f
  filter_upwards [hj,G23.FixedProjection.white_after w t _ hT f] with ω hω hw
  rw [hw,discrepancy,hω,add_sub_cancel_left]
  simp only [Gaussian.Multiplier.noise,dite_eq_left hg]

theorem jump_slice {α : Stable.Index} (ok : RootAux.Admissible α.val γ) (c : Scheme α.val)
    {J : Stable.MarkedPRM α P F₀} (hl : Realized P F₀ L V)
    (ha : (fun ω => (L ω).2) =ᵐ[P] pack ∘ fullArray J .all)
    (eq : ClockRoot.MarkedEquation J c γ μ Z (V i)) :
    Slice (config ok) c (jumpMod α) P L i μ Z := by
  have hp : MarkedPath J c γ μ Z (V i) :=
    ⟨⟨ok.power,ok.sub⟩,eq.choose,eq.choose_spec⟩
  obtain ⟨I,hI,_⟩ := stable_limit_ramps J c ok.power ok.sub (hl.pred i) (hl.localField i)
  let A : Noise Ω := fun t g => I g t
  have hA : MarkedSignal J c γ (V i) A := hI
  refine (tested_jump ok c hl (hl.localField i) ha hA).slice
    (fun t => (eq.choose.adapted t).mono (F₀.le _) le_rfl) ?_
  intro t ht f hf T hT
  obtain ⟨K,hK,hj⟩ := (marked_regularized_bounds hp le_rfl).2 t ht f hf
  have hh := hK.unique (hI _ (backward_good t t f)).1
  filter_upwards [hj,G23.FixedProjection.jump_after t _ hT f hK,hh] with ω hω hw hu
  change _ = I (backward t t f) (↑(T+1 : ℕ)) ω
  rw [← hu,hw,discrepancy,hω,add_sub_cancel_left]

end DotIntegrals.Regularization
end
