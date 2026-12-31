import Unified.Local17.DriverSpectral
import Unified.Local17.Realization
import Unified.Local17.DescentInput

/-! Only a physical down-deviation is retained among the analytic
one-state inputs. The deterministic family is chosen afresh at each
nonzero state and the driver kernel acts on all states. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v
variable {K : Law} {b α γ C : ℝ}

theorem actual_descent (actual : actualLaw.{v} K α γ) {A : ℝ} (ha : 0 ≤ A)
    (descent : ∀ μ : State, 1 ≤ Z μ →
      down K b μ.val ≤ A * ((1+Z μ)/2)^(-32:ℝ)) :
    tail26 K b ((1+A)*2^32) := by
  obtain ⟨laws,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov laws
  exact fun μ => (descent_input ha μ (unit μ.val) (descent μ)).2

theorem actual_spectral (actual : actualLaw.{v} K α γ)
    (tail : tail26 K b C) (z : scaling K (powerIndex α γ))
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (vague : testSmoothing (transition K (powerIndex α γ) b) (1/8)) (access : zoomAccess K (powerIndex α γ) b)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * readQ K focus (powerIndex α γ) (b^n) wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K (powerIndex α γ) b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K (powerIndex α γ) b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K (powerIndex α γ) b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s G μ = s ^ ρ * G μ := by
  obtain ⟨laws,unit,hz⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov laws
  obtain ⟨ν⟩ := inhabited_state
  have hc : 0 ≤ C := (mul_nonneg (pow_nonneg (by linarith [zn ν] : 0 ≤ 1+Z ν) 26)
    (show 0 ≤ down K b ν.val from measureReal_nonneg)).trans (tail ν)
  have start (μ : State) : driverStart K b C μ.val := ⟨unit μ.val,tail μ⟩
  exact driver_spectral start hz z (power_half actual) hb surv vague access hc
    hB hd ph cover num events weights

end Unified.Local17.Physical

#check Unified.Local17.Physical.actual_descent
#print axioms Unified.Local17.Physical.actual_descent
#check Unified.Local17.Physical.actual_spectral
#print axioms Unified.Local17.Physical.actual_spectral
