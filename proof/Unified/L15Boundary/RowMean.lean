import Unified.L15Boundary.Grid
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Process.Filtration

/-! The endpoint conditional expectations are taken in the actual label
filtration. Weights at later labels are never pulled through earlier pasts. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive

variable {ι : Type*} [Fintype ι] {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C B R A : ℝ}

def weighted (B : ℝ) (w U : ι → Ω → ℝ) (e : ι) (a : Ω) :=
  w e a / B * U e a

/-- Only the one-coordinate conditional estimate is used here. -/
theorem endpoint_mean {m₀ : MeasurableSpace Ω} (le : m₀ ≤ m) (hb : 0 < B)
    {w U : Ω → ℝ} (mw : Measurable[m₀] w)
    (bw : ∀ᵐ a ∂P, 0 ≤ w a ∧ w a ≤ B) (iu : Integrable U P)
    (u : ∀ᵐ a ∂P, P[U | m₀] a ≤ C * B) :
    Integrable w P ∧ Integrable (fun a => w a / B * U a) P ∧
    (∫ a, w a / B * U a ∂P) ≤ C * ∫ a, w a ∂P := by
  let b := fun a => w a / B
  have mw' := mw.mono le le_rfl
  have iw : Integrable w P := (integrable_const B).mono' mw'.aestronglyMeasurable
    (bw.mono fun a h => (Real.norm_of_nonneg h.1).le.trans h.2)
  have mb : Measurable[m₀] b := mw.div_const _
  have bd : ∀ᵐ a ∂P, ‖b a‖ ≤ 1 := by
    filter_upwards [bw] with a h
    rw [Real.norm_of_nonneg (show 0 ≤ b a from div_nonneg h.1 hb.le)]
    exact (div_le_one hb).mpr h.2
  have ib : Integrable (b * U) P :=
    iu.bdd_mul (mb.mono le le_rfl).aestronglyMeasurable bd
  have pull := condExp_mul_of_stronglyMeasurable_left mb.stronglyMeasurable ib iu
  refine ⟨iw,ib,?_⟩
  change (∫ a, (b * U) a ∂P) ≤ _
  rw [← integral_condExp le,← integral_const_mul]
  refine integral_mono_ae integrable_condExp (iw.const_mul C) ?_
  filter_upwards [pull,bw,u] with a h e f
  rw [h,Pi.mul_apply]
  refine (mul_le_mul_of_nonneg_left f (show 0 ≤ b a from div_nonneg e.1 hb.le)).trans_eq ?_
  unfold b
  field_simp

/-- Sum the products with the row on each sample before bounding the
outer expectation. This also works when the weights are dependent. -/
theorem row_mean {z : Ω → ℝ} (iz : Integrable z P) (nz : ∀ᵐ a ∂P, 0 ≤ z a)
    (w : ι → Ω → ℝ) (mw : ∀ f, Measurable (w f))
    (bw : ∀ f, ∀ᵐ a ∂P, 0 ≤ w f a ∧ w f a ≤ B) (k : ι → ℝ)
    (row : ∀ᵐ a ∂P, ∑ f, k f * w f a ≤ R) :
    ∑ f, k f * (∫ a, z a * w f a ∂P) ≤ R * ∫ a, z a ∂P := by
  let V := fun f a => k f * (z a * w f a)
  have iv (f : ι) : Integrable (V f) P :=
    (iz.mul_bdd (mw f).aestronglyMeasurable
      ((bw f).mono fun a h => (Real.norm_of_nonneg h.1).le.trans h.2)).const_mul _
  have e (f : ι) : k f * (∫ a, z a * w f a ∂P) = ∫ a, V f a ∂P :=
    (integral_const_mul _ _).symm
  simp_rw [e]
  rw [← integral_finsetSum Finset.univ (f := V) (fun i _ => iv i),← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ (f := V) (fun i _ => iv i)) (iz.const_mul R) ?_
  filter_upwards [row,nz] with a h ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h ha)
  rw [Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl (fun f _ => by unfold V; ring))

def charge (P : Measure Ω) (w z : ι → Ω → ℝ) (k : ι → ι → ℝ) (e f : ι) :=
  k e f * (∫ a, z e a * w f a ∂P)

theorem charges {w z : ι → Ω → ℝ} {k : ι → ι → ℝ} {L : ℝ}
    (hc : 0 ≤ C) (hr : 0 ≤ R)
    (mw : ∀ f, Measurable (w f)) (bw : ∀ f, ∀ᵐ a ∂P, 0 ≤ w f a ∧ w f a ≤ B)
    (iw : ∀ f, Integrable (w f) P)
    (total : ∀ᵐ a ∂P, ∑ f, w f a ≤ L)
    (iz : ∀ e, Integrable (z e) P) (nz : ∀ e, ∀ᵐ a ∂P, 0 ≤ z e a)
    (ez : ∀ e, (∫ a, z e a ∂P) ≤ C * ∫ a, w e a ∂P)
    (row : ∀ e, ∀ᵐ a ∂P, ∑ f, k e f * w f a ≤ R) :
    ∑ e, ∑ f, charge P w z k e f ≤ R * (C * L) := by
  have sum : ∑ f, (∫ a, w f a ∂P) ≤ L := by
    rw [← integral_finsetSum Finset.univ (f := w) (fun i _ => iw i)]
    have h := integral_mono_ae (integrable_finsetSum Finset.univ (f := w) (fun i _ => iw i))
      (integrable_const L) total
    simpa only [integral_const,probReal_univ,one_smul] using h
  calc
    _ ≤ ∑ e, R * (∫ a, z e a ∂P) := Finset.sum_le_sum fun e _ =>
        row_mean (iz e) (nz e) w mw bw (k e) (row e)
    _ ≤ ∑ e, R * (C * ∫ a, w e a ∂P) := Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (ez e) hr
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum hc) hr

theorem square_sum {z : ι → Ω → ℝ} (iz : ∀ e, Integrable (z e) P)
    (bz : ∀ e, ∀ᵐ a ∂P, 0 ≤ z e a ∧ z e a ≤ 1) :
    Integrable (fun a => (∑ e, z e a)^2) P ∧
      (∫ a, (∑ e, z e a)^2 ∂P) = ∑ e, ∑ f, ∫ a, z e a * z f a ∂P := by
  let v (e f : ι) (a : Ω) := z e a * z f a
  have iv (e f : ι) : Integrable (v e f) P :=
    (iz e).mul_bdd (iz f).aestronglyMeasurable ((bz f).mono
      fun a h => (Real.norm_of_nonneg h.1).le.trans h.2)
  let u (e : ι) (a : Ω) := ∑ f, v e f a
  have iu (e : ι) : Integrable (u e) P :=
    integrable_finsetSum Finset.univ (f := v e) (fun f _ => iv e f)
  have eq (a : Ω) : (∑ e, z e a)^2 = ∑ e, u e a := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum,u,v]
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (f := u) (fun e _ => iu e),?_⟩
  rw [integral_finsetSum _ (f := u) (fun e _ => iu e)]
  exact Finset.sum_congr rfl (fun e _ => integral_finsetSum _ (f := v e) (fun f _ => iv e f))

theorem sum_pairs {u v g : ι → ι → ℝ} (ha : 0 ≤ A)
    (point : ∀ e f, g e f ≤ u e f + A * (v e f + v f e))
    {U V : ℝ} (b₁ : ∑ e, ∑ f, u e f ≤ U) (b₂ : ∑ e, ∑ f, v e f ≤ V) :
    ∑ e, ∑ f, g e f ≤ U + A * (V + V) := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) fun f _ => point e f).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  have b₃ : ∑ e, ∑ f, v f e ≤ V := by rw [Finset.sum_comm]; exact b₂
  exact add_le_add b₁ (mul_le_mul_of_nonneg_left (add_le_add b₂ b₃) ha)

end SHEUnified.PairFive
