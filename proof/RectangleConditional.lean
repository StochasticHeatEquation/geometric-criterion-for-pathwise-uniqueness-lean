import RectangleMean
open MeasureTheory Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

theorem product_estimate {G : MeasurableSpace Ω} (hg : G ≤ m) {X Y : Ω → ℝ} {b : ℝ}
    (hx : Integrable X P) (hy : Integrable Y P) (hm : Measurable[G] Y)
    (hn : ∀ z, 0 ≤ Y z) (hi : Integrable (Y * X) P)
    (h : P[X | G] ≤ᵐ[P] fun _ => b) :
    (∫ z, Y z * X z ∂P) ≤ b * ∫ z, Y z ∂P := by
  letI : MeasurableSpace Ω := m
  have he := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi hx
  rw [← integral_const_mul]
  change (∫ z, (Y * X) z ∂P) ≤ _
  rw [← integral_condExp hg]
  refine integral_mono_ae integrable_condExp (hy.const_mul b) ?_
  filter_upwards [he,h] with z hz hb
  rw [hz,Pi.mul_apply,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (hn z)

theorem budget (F : Filtration ℝ≥0 m) (S : Finset ι) (s : ι → ℝ≥0)
    (k b : ι → ι → ℝ) (A : ι → Ω → ℝ) {D K : ℝ}
    (hm : ∀ i, Measurable[F (s i)] (A i))
    (ha : ∀ i z, 0 ≤ A i z ∧ A i z ≤ D)
    (hk : ∀ i j, 0 ≤ k i j)
    (hc : ∀ i ∈ S, ∀ j ∈ S, s j ≤ s i → P[A i | F (s j)] ≤ᵐ[P] fun _ => b i j)
    (hb : ∀ j ∈ S, (∑ i ∈ S, if s j ≤ s i then k i j * b i j else 0) ≤ K) :
    (∫ z, spend S s k A z ∂P) ≤ K * ∫ z, ∑ i ∈ S, A i z ∂P := by
  have am (i) := (hm i).mono (F.le (s i)) le_rfl
  have ia (i) : Integrable (A i) P := (integrable_const (μ:=P) D).mono_nonneg
    (am i).aestronglyMeasurable (.of_forall fun z => (ha i z).1) (.of_forall fun z => (ha i z).2)
  have ip (i j) : Integrable (A j * A i) P := ((ia i).const_mul D).mono_nonneg
    ((am j).mul (am i)).aestronglyMeasurable
    (.of_forall fun z => mul_nonneg (ha j z).1 (ha i z).1)
    (.of_forall fun z => mul_le_mul_of_nonneg_right (ha j z).2 (ha i z).1)
  let f := fun i j z => if s j ≤ s i then k i j * (A j z * A i z) else 0
  have fi (i j) : Integrable (f i j) P := by
    by_cases h : s j ≤ s i
    · simpa only [f,ite_eq_left h,Pi.mul_apply] using (ip i j).const_mul (k i j)
    · simp [f,h]
  have eq (z) : spend S s k A z = ∑ j ∈ S, ∑ i ∈ S, f i j z := by
    unfold spend cost
    rw [sum_comm (s:=S) (t:=S) (f:=fun j i => f i j z)]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : s j ≤ s i <;> simp [f,h] <;> ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => fi i j)),
    integral_finsetSum _ (fun i _ => ia i),mul_sum]
  apply sum_le_sum
  intro j hj
  rw [integral_finsetSum _ (fun i _ => fi i j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb j hj) (integral_nonneg fun z => (ha j z).1))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases h : s j ≤ s i
  · simp only [f,ite_eq_left h,integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (product_estimate (F.le (s j)) (ia i) (ia j)
      (hm j) (fun z => (ha j z).1) (ip i j) (hc i hi j hj h)) (hk i j)
  · simp [f,h]

#print axioms budget
end RectangleScreen
