import RectangleMetric

open MeasureTheory Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*} [DecidableEq ι] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

def spend (S : Finset ι) (s : ι → ℝ≥0) (k : ι → ι → ℝ) (a : ι → Ω → ℝ) (z : Ω) :=
  ∑ i ∈ S, a i z * cost S s k (fun j => a j z) i

theorem screen (F : Filtration ℝ≥0 m) (S : Finset ι) (t : ι → ℝ≥0) (x : ι → ℝ)
    {h β L c a : ℝ} (hh : 0 < h) (hb : 0 ≤ β) (hl : 0 < L)
    (A : ι → Ω → ℝ)
    (hm : ∀ i, Measurable[F (t i - h.toNNReal)] (A i))
    (ha : ∀ i z, 0 ≤ A i z ∧ A i z ≤ h^a)
    (hmean : c ≤ ∫ z, ∑ i ∈ S, A i z ∂P)
    (he : (∫ z, spend S (fun i => t i - h.toNNReal) (kernel t x h β) A z ∂P) ≤ L*c/2) :
    ∃ w : ι → Ω → ℝ,
      (∀ i, Measurable[F (t i - h.toNNReal)] (w i)) ∧
      (∀ i z, 0 ≤ w i z ∧ w i z ≤ A i z) ∧
      c/2 ≤ (∫ z, ∑ i ∈ S, w i z ∂P) ∧
      ∀ z e R, √h ≤ R → R ≤ 2 →
        ∑ i ∈ S.filter (fun i => d t x e i ≤ R), w i z ≤ (2:ℝ)^β*L*R^β := by
  let s := fun i => t i - h.toNNReal
  let k := kernel t x h β
  let w := fun i z => keep S s k (fun j => A j z) L i
  have mw (i) : Measurable[F (s i)] (w i) := causal F S s k A hm L i
  have bw (i z) : 0 ≤ w i z ∧ w i z ≤ A i z := by
    unfold w keep
    split <;> simp [(ha i z).1]
  refine ⟨w,mw,bw,?_, fun z e R hr _ =>
    parabolic S t x (fun i => A i z) hh hb hr hl.le (fun i => (ha i z).1) e⟩
  have am (i) := (hm i).mono (F.le (s i)) le_rfl
  have ia (i) : Integrable (A i) P := (integrable_const (μ:=P) (h^a)).mono_nonneg
    (am i).aestronglyMeasurable (.of_forall fun z => (ha i z).1) (.of_forall fun z => (ha i z).2)
  have iw (i) : Integrable (w i) P := (ia i).mono_nonneg
    ((mw i).mono (F.le (s i)) le_rfl).aestronglyMeasurable
    (.of_forall fun z => (bw i z).1) (.of_forall fun z => (bw i z).2)
  have hk (i j) : 0 ≤ k i j := Real.rpow_nonneg (le_max_of_le_left (Real.sqrt_nonneg _)) _
  have ie : Integrable (spend S s k A) P := by
    unfold spend cost
    apply integrable_finsetSum
    intro i _
    simp_rw [mul_sum]
    apply integrable_finsetSum
    intro j _
    by_cases hji : s j ≤ s i
    · simp only [ite_eq_left hji]
      refine ((ia j).const_mul (k i j) |>.const_mul (h^a)).mono_nonneg
        ((am i).mul (measurable_const.mul (am j))).aestronglyMeasurable ?_ ?_
      · exact .of_forall fun z => mul_nonneg (ha i z).1 (mul_nonneg (hk i j) (ha j z).1)
      · exact .of_forall fun z => mul_le_mul_of_nonneg_right (ha i z).2 (mul_nonneg (hk i j) (ha j z).1)
    · simp [hji]
  have isA := integrable_finsetSum S (fun i _ => ia i)
  have isW := integrable_finsetSum S (fun i _ => iw i)
  have hbound := integral_mono ((isA.sub isW).const_mul L) ie
    (fun z => loss (L:=L) (S:=S) (t:=s) hk (fun j => (ha j z).1))
  simp only [Pi.sub_apply,integral_const_mul,integral_sub isA isW] at hbound
  have hfinal := hbound.trans he
  apply le_of_mul_le_mul_left _ hl
  nlinarith [mul_le_mul_of_nonneg_left hmean hl.le]

#print axioms screen
end RectangleScreen
