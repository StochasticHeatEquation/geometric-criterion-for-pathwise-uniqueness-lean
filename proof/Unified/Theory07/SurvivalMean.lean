import Unified.Theory07.UniformLoss
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {X : Ω → ℝ} {J i : ℕ} {q K u C : ℝ} {π₀ : Measure ℝ}

variable [IsProbabilityMeasure π₀]

def survival (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (J : ℕ) (u K q x : ℝ) :=
  P.real (failure (fun _ => x) W J u K q)ᶜ

def liftW (W : ℝ≥0 → Ω → ℝ) := fun t (z : ℝ × Ω) => W t z.2

theorem brownian_lift (h : IsBrownianReal W P) (π₀ : Measure ℝ) [IsProbabilityMeasure π₀] :
    IsBrownianReal (liftW W) (π₀.prod P) where
  hasLaw I := (h.hasLaw I).comp (measurePreserving_snd (μ := π₀) (ν := P)).hasLaw
  cont := (measurePreserving_snd (μ := π₀) (ν := P)).quasiMeasurePreserving.tendsto_ae.eventually h.cont

omit [IsProbabilityMeasure P] in
theorem indicator_mean {S : Set Ω} (hm : NullMeasurableSet S P) :
    (∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂P) = P.real S := by
  rw [integral_indicator₀ hm,setIntegral_const,smul_eq_mul,mul_one]

theorem survival_mean (h : IsBrownianReal W P) (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
    (J : ℕ) (u K q : ℝ) :
    Integrable (survival W P J u K q) π₀ ∧
    (∫ x, survival W P J u K q x ∂π₀) =
      1 - (π₀.prod P).real (failure Prod.fst (liftW W) J u K q) := by
  let S := failure Prod.fst (liftW W) J u K q
  have hs : NullMeasurableSet S (π₀.prod P) :=
    failure_nullMeas (brownian_lift h π₀) measurable_fst.aemeasurable J u K q
  let F := Sᶜ.indicator (fun _ => (1 : ℝ))
  have hi : Integrable F (π₀.prod P) := (integrable_const _).indicator₀ hs.compl
  have he : survival W P J u K q = fun x => ∫ ω, F (x,ω) ∂P := by
    funext x
    let A := failure (fun _ => x) W J u K q
    have hx : NullMeasurableSet A P :=
      failure_nullMeas h aemeasurable_const J u K q
    have hfe : (fun ω => F (x,ω)) = Aᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      have hmem : (x,ω) ∈ S ↔ ω ∈ A := by simp [S,A,failure,hits,pathAbs,liftW]
      by_cases hw : ω ∈ A
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hw)]
        exact indicator_of_notMem (notMem_compl_iff.mpr (hmem.mpr hw)) _
      · rw [indicator_of_mem (show ω ∈ Aᶜ from hw)]
        exact indicator_of_mem (show (x,ω) ∈ Sᶜ from mt hmem.mp hw) _
    rw [hfe,indicator_mean hx.compl]
    rfl
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod F hi,← probReal_compl_eq_one_sub₀ hs]
  exact indicator_mean hs.compl

theorem integrated_loss (h : IsBrownianReal W P)
    (hi : Integrable (fun x => x^4) π₀)
    (hm : (∫ x, x^4 ∂π₀) ≤ C*s J ^ 2) (hK : 0 < K) (hq : 2 < q) (u : ℝ) :
    1 - (∫ x, survival W P J u K q x ∂π₀) ≤ lossBound J K q C := by
  rw [(survival_mean h π₀ J u K q).2,sub_sub_cancel]
  exact loss_bound (brownian_lift h π₀) (measurePreserving_fst (μ := π₀) (ν := P)).hasLaw hi hm hK hq u

theorem deficit_bound (h : IsBrownianReal W P)
    (hi : Integrable (fun x => x^4) π₀)
    (hm : (∫ x, x^4 ∂π₀) ≤ C*s J ^ 2) (hK : 0 < K) (hq : 2 < q) (u : ℝ)
    {m : ℝ} (hmass : 0 ≤ m) :
    m - m * (∫ x, survival W P J u K q x ∂π₀) ≤ m * lossBound J K q C := by
  simpa only [mul_sub,mul_one] using
    mul_le_mul_of_nonneg_left (integrated_loss h hi hm hK hq u) hmass

#print axioms brownian_lift
#print axioms indicator_mean
#print axioms survival_mean
#print axioms integrated_loss
#print axioms deficit_bound
end Unified.Theory07.Killing
