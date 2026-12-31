import CMImageBranch
import Mathlib.Probability.ConditionalExpectation

/-! Conditional lower bound survives localization of the Gaussian
likelihood. The original success event may depend on the whole past up
to the terminal cut. No independence of that event and the cell is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

def ticket (S : Set WhiteData) : Ω → ℝ :=
  (whiteRecord W ⁻¹' S).indicator (fun _ => (1:ℝ))

theorem ticket_int {S : Set WhiteData} (hs : MeasurableSet S) : Integrable (ticket W S) P :=
  (integrable_const _).indicator (white_meas W hs)

def penalty (B : NoiseSet) (R : ℝ) (ω : Ω) :=
  (W.value B ω / Real.sqrt (volume.real B.carrier))^2 / R^2

theorem penalty_int (B : NoiseSet) (R : ℝ) : Integrable (penalty W B R) P := by
  have hi := (memLp_two_iff_integrable_sq (W.measurable B).aestronglyMeasurable).mp
    (W.secondMoment B).1
  unfold penalty
  simp only [div_pow]
  exact (hi.div_const _).div_const _

theorem penalty_cond (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {s : ℝ≥0} (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1) (R : ℝ) :
    P[penalty W B R | F s] =ᵐ[P] fun _ => 1/R^2 := by
  have hm : Measurable[futureNoise W.value s] (W.value B) :=
    Measurable.of_comap_le (le_iSup (fun A : {A : NoiseSet // ∀ p ∈ A.carrier, (s:ℝ) < p.1} =>
      MeasurableSpace.comap (W.value A.val) inferInstance) ⟨B,hs⟩)
  have hg : Measurable[futureNoise W.value s] (penalty W B R) :=
    ((hm.div_const _).pow_const 2).div_const _
  have hc := condExp_indep_eq (white_future_le W s) (F.le s)
    hg.stronglyMeasurable (W.future s).symm
  have hi : (∫ ω, penalty W B R ω ∂P) = 1/R^2 := by
    simp only [penalty,div_pow,integral_div,Real.sq_sqrt hB.le,
      (W.secondMoment B).2,div_self hB.ne']
  exact hc.trans (Eventually.of_forall fun _ => hi)

theorem radius_exists {p : ℝ} (hp : 0 < p) :
    ∃ R : ℝ, 0 < R ∧ 1/R^2 ≤ p/2 := by
  refine ⟨Real.sqrt (2/p),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),one_div,inv_div]

theorem branch_probability (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {s : ℝ≥0} (hs : ∀ z ∈ B.carrier, (s:ℝ) < z.1)
    {S C : Set WhiteData} (mS : MeasurableSet S) (mC : MeasurableSet C)
    {Z w : WhiteData → ℝ} {R p : ℝ} (hr : 0 < R) (hp : 1/R^2 ≤ p/2)
    (hz : ∀ᵐ ω ∂P, Z (whiteRecord W ω) = W.value B ω / Real.sqrt (volume.real B.carrier))
    (hc : ∀ᵐ a ∂P.map (whiteRecord W), a ∈ C ↔ a ∈ S ∧ |Z a| ≤ R)
    (hS : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) → p ≤ P[ticket W S | F s] ω) :
    ∀ᵐ ω ∂P, {ω | 0 < w (whiteRecord W ω)}.indicator (fun _ => p/2) ω ≤
      P[ticket W C | F s] ω := by
  have hle : ticket W S ≤ᵐ[P] ticket W C + penalty W B R := by
    filter_upwards [hz,ae_of_ae_map (white_meas W).aemeasurable hc] with ω hω ha
    have h0 : 0 ≤ penalty W B R ω := by unfold penalty; positivity
    have h1 : 0 ≤ ticket W C ω := indicator_nonneg (fun _ _ => zero_le_one) _
    rw [Pi.add_apply]
    by_cases h : whiteRecord W ω ∈ S
    · have h' : ticket W S ω = 1 := indicator_of_mem (show ω ∈ whiteRecord W ⁻¹' S from h) _
      rw [h']
      by_cases ht : |Z (whiteRecord W ω)| ≤ R
      · have eq : ticket W C ω = 1 := indicator_of_mem (show ω ∈ whiteRecord W ⁻¹' C from ha.mpr ⟨h,ht⟩) _
        rw [eq]
        exact le_add_of_nonneg_right h0
      · apply le_add_of_nonneg_of_le h1
        rw [penalty,← hω,le_div_iff₀ (by positivity : 0 < R^2),one_mul]
        exact (pow_le_pow_left₀ hr.le (not_le.mp ht).le 2).trans_eq (sq_abs _)
    · have eq : ticket W S ω = 0 := indicator_of_notMem (show ω ∉ whiteRecord W ⁻¹' S from h) _
      exact eq.trans_le (add_nonneg h1 h0)
  have hi := ticket_int W mC
  have hj := penalty_int W B R
  have hmono := condExp_mono (m:=F s) (ticket_int W mS) (hi.add hj) hle
  have h0 : 0 ≤ᵐ[P] P[ticket W C | F s] := condExp_nonneg
    (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  filter_upwards [hS,hmono,condExp_add hi hj (F s),penalty_cond W B hB hs R,h0]
    with ω h h' he hpen hn
  rw [he,Pi.add_apply,hpen] at h'
  by_cases ha : 0 < w (whiteRecord W ω)
  · rw [indicator_of_mem (show ω ∈ {ω | 0 < w (whiteRecord W ω)} from ha)]
    linarith [h ha]
  · rw [indicator_of_notMem (show ω ∉ {ω | 0 < w (whiteRecord W ω)} from ha)]
    exact hn

end DotCM.Mix
#check @DotCM.Mix.ticket_int
#print axioms DotCM.Mix.ticket_int
#check @DotCM.Mix.penalty_int
#print axioms DotCM.Mix.penalty_int
#check @DotCM.Mix.penalty_cond
#print axioms DotCM.Mix.penalty_cond
#check @DotCM.Mix.radius_exists
#print axioms DotCM.Mix.radius_exists
#check @DotCM.Mix.branch_probability
#print axioms DotCM.Mix.branch_probability
