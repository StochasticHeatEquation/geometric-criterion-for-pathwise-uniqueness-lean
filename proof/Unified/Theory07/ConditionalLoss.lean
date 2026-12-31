import Unified.Theory07.SurvivalMean
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {X : Ω → ℝ} {J i : ℕ} {q K u C : ℝ} {π₀ : Measure ℝ}

/-- The exit bound with the quantifiers of brownian-killing-loss. -/
theorem brownian_killing_loss (h : IsBrownianReal W P) (hx : HasLaw X π₀ P)
    (hi : Integrable (fun x => x^4) π₀) (hm : (∫ x, x^4 ∂π₀) ≤ C*s J ^ 2)
    (hK : 0 < K) (hq : 2 < q) (hu : u ≤ 1 - s J) :
    NullMeasurableSet (failure X W J u K q) P ∧
    P.real (failure X W J u K q) ≤
      16*C/K^4 * s J ^ (2 - 4/q) +
        ∑ i ∈ Finset.Icc 1 J, 4*exp (-(K^2)*s i ^ (2/q-1)/16) ∧
    (1 ≤ J → (⋃ i ∈ Finset.Icc 1 J, stage J i u) = {t : ℝ≥0 | (t : ℝ) ≤ u}) ∧
    TendstoUniformly (fun k j => lossBound j k q C) (fun _ => 0) atTop := by
  have hC : 0 ≤ C := by
    have hn : 0 ≤ C*s J^2 :=
      (integral_nonneg (fun x : ℝ => show 0 ≤ x^4 by positivity)).trans hm
    exact nonneg_of_mul_nonneg_left hn (pow_pos (s_pos J) 2)
  exact ⟨failure_nullMeas h hx.aemeasurable J u K q,loss_bound h hx hi hm hK hq u,
    fun hJ => stage_cover hJ hu,loss_limit hq hC⟩

/-- Use precisely the paper's time domain for the two mass processes. -/
abbrev Clock := Icc (0 : ℝ) 2
def startTime : Clock := ⟨0,mem_Icc.mpr ⟨le_rfl,by norm_num⟩⟩

theorem startTime_le (u : Clock) : startTime ≤ u := u.property.1

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {μ : Measure Ξ}
  {ℱ : Filtration Clock mΞ} {M B : Clock → Ξ → ℝ} {A : Set Ξ} {law₀ : Ξ → Measure ℝ}

/-- Conditional mean hypothesis from success-transfer on the starting event. -/
def StartMean (μ : Measure Ξ) (ℱ : Filtration Clock mΞ) (M B : Clock → Ξ → ℝ)
    (A : Set Ξ) (law₀ : Ξ → Measure ℝ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (J : ℕ) (u : Clock) (K q C : ℝ) : Prop :=
  ∀ᵐ z ∂μ, (z ∉ A → M startTime z = 0) ∧ (z ∈ A →
    0 ≤ M startTime z ∧ IsProbabilityMeasure (law₀ z) ∧ Integrable (fun x => x^4) (law₀ z) ∧
    (∫ x, x^4 ∂law₀ z) ≤ C*s J ^ 2 ∧
    μ[B u | ℱ startTime] z = M startTime z * ∫ x, survival W P J u K q x ∂law₀ z)

theorem conditional_loss (h : IsBrownianReal W P) (hM : Martingale M ℱ μ)
    (hB : Supermartingale B ℱ μ) {u : Clock} (hb : 0 ≤ᵐ[μ] B u)
    (hstart : StartMean μ ℱ M B A law₀ W P J u K q C) (hK : 0 < K) (hq : 2 < q) :
    μ[M u - B u | ℱ startTime] ≤ᵐ[μ] fun z => M startTime z * lossBound J K q C := by
  filter_upwards [hstart,condExp_sub (hM.integrable u) (hB.integrable u) (ℱ startTime),
    hM.condExp_ae_eq (startTime_le u),condExp_nonneg (m := ℱ startTime) hb]
    with z hz hsub hmart hpos
  rw [hsub,Pi.sub_apply,hmart]
  by_cases ha : z ∈ A
  · obtain ⟨hm,hlaw₀,hint,hfour,he⟩ := hz.2 ha
    rw [he]
    exact deficit_bound h hint hfour hK hq u hm
  · rw [hz.1 ha,zero_mul]
    exact sub_le_self _ hpos

/-- The same K threshold applies for every level, observation time and realized start. -/
theorem success_transfer_eighth (h : IsBrownianReal W P) (hq : 2 < q) (hC : 0 ≤ C) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, ∀ u : Clock,
      ∀ {M B : Clock → Ξ → ℝ} {ℱ : Filtration Clock mΞ} {A : Set Ξ} {law₀ : Ξ → Measure ℝ},
      Martingale M ℱ μ → Supermartingale B ℱ μ → 0 ≤ᵐ[μ] B u →
      StartMean μ ℱ M B A law₀ W P J u K q C →
      μ[M u - B u | ℱ startTime] ≤ᵐ[μ] fun z => M startTime z / 8 := by
  obtain ⟨K₀,h1,h0⟩ := uniform_threshold hq hC (by norm_num : (0 : ℝ) < 1/8)
  refine ⟨K₀,h1,?_⟩
  intro K hK J u M B ℱ A law₀ hM hB hb hs
  filter_upwards [hs,conditional_loss h hM hB hb hs (by linarith) hq] with z hz he
  have hm : 0 ≤ M startTime z := by
    by_cases ha : z ∈ A
    · exact (hz.2 ha).1
    · exact (hz.1 ha).ge
  exact he.trans (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (h0 K hK J).le hm)

#print axioms brownian_killing_loss
#print axioms startTime_le
#print axioms conditional_loss
#print axioms success_transfer_eighth
end Unified.Theory07.Killing
