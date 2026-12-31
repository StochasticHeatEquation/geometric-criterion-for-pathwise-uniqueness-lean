import DotStages

/-! Identification of all components on one limiting filtered space.
The input law concerns only the densities and packed driver. The claims
do not assume any law convergence of the integrals, a limit process or
a weak equation at the limit. -/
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
    {ν : ℕ → Fin m → FiniteMeasure ℝ} {μ : Fin m → FiniteMeasure ℝ}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)}

theorem recover_white (ok : RootAux.Admissible 2 γ)
    {s : ℕ → Scheme 2} {b : Scheme 2} (reg : (config ok).Regime s b)
    (Bn : ∀ n, WhiteNoise (Pn n) (Fn n)) (B : WhiteNoise P F₀)
    (rn : ∀ n, (fun ω => (X n ω).2) =ᵐ[Pn n] packWhite ∘ whiteSheet (Bn n))
    (rl : (fun ω => (L ω).2) =ᵐ[P] packWhite ∘ whiteSheet B)
    (hn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (hl : Realized P F₀ L V)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (eq : ∀ n i, ClockRoot.WhiteEquation (Bn n) (s n) γ (ν n i) (Y n i) (U n i))
    (law : TendstoInDistribution X atTop L Pn P) :
    ∃ Z : Fin m → Paths.Process Ω, ∀ i, ClockRoot.WhiteEquation B b γ (μ i) (Z i) (V i) := by
  have component (i : Fin m) : ∃ Z, ClockRoot.WhiteEquation B b γ (μ i) Z (V i) := by
    choose Hn hs hav using fun n => white_stage ok (s n) (hn n) (rn n) (eq n i)
    obtain ⟨w,_⟩ := realized_white B b ok.power ok.sub (hl.pred i) (hl.localField i)
    have ht := tested_white ok b hl rl w
    have sm : Small whiteModulus := fun _ he _ hη => white_small he hη
    have he := tested_average reg sm hs ht law hn hl (init i) hav
    obtain ⟨Z,hZ,_,hw⟩ := gaussian_recovery ok.power ok.sub (hl.pred i) (hl.localField i) w he
    exact ⟨Z,hZ,hw⟩
  choose Z hZ using component
  exact ⟨Z,hZ⟩

theorem recover_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {s : ℕ → Scheme α.val} {b : Scheme α.val} (reg : (config ok).Regime s b)
    (Bn : ∀ n, Stable.MarkedPRM α (Pn n) (Fn n)) (B : Stable.MarkedPRM α P F₀)
    (rn : ∀ n, (fun ω => (X n ω).2) =ᵐ[Pn n] pack ∘ fullArray (Bn n) .all)
    (rl : (fun ω => (L ω).2) =ᵐ[P] pack ∘ fullArray B .all)
    (hn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (hl : Realized P F₀ L V)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (eq : ∀ n i, ClockRoot.MarkedEquation (Bn n) (s n) γ (ν n i) (Y n i) (U n i))
    (law : TendstoInDistribution X atTop L Pn P) :
    ∃ Z : Fin m → Paths.Process Ω, ∀ i, ClockRoot.MarkedEquation B b γ (μ i) (Z i) (V i) := by
  have component (i : Fin m) : ∃ Z, ClockRoot.MarkedEquation B b γ (μ i) Z (V i) := by
    choose Hn hs hav using fun n => jump_stage ok (s n) (hn n) (rn n) (eq n i)
    obtain ⟨I,hI,_⟩ := stable_limit_ramps B b ok.power ok.sub (hl.pred i) (hl.localField i)
    let H : Noise Ω := fun t g => I g t
    have hH : MarkedSignal B b γ (V i) H := hI
    have ht := tested_jump ok b hl (hl.localField i) rl hH
    have he := tested_average reg (jump_small α) hs ht law hn hl (init i) hav
    obtain ⟨Z,hZ,_,hw⟩ := stable_recovery ok.power ok.sub (hl.pred i) (hl.localField i) hH he
    exact ⟨Z,hZ,hw⟩
  choose Z hZ using component
  exact ⟨Z,hZ⟩

end DotIntegrals.Regularization
end
