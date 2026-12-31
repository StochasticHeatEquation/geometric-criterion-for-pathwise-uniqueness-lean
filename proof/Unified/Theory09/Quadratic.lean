import Unified.Theory09.Prefactor
import Unified.Theory09.Unit

open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory09

def readAtom (v : ℝ → ℝ) (y b : ℝ) (f : ℝ → ℝ) :=
  (∫ s, v s * f s) + b * f y

/-- Pair test evaluated after inserting weighted mass b at y.
The double pairing is taken against the new state in both slots. -/
def updatedPair (A : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (y b : ℝ) :=
  let z := (∫ s, v s) + b
  A z * (readAtom v y b (fun s => readAtom v y b (K s)) / z^2)

theorem pairIncrement_identity {v : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hv : Integrable v volume) (hm : Measurable v) (hv₀ : ∀ s, 0 ≤ v s)
    (hz : 0 < ∫ s, v s) (hk : Measurable (Function.uncurry K)) (hK : ∀ s t, |K s t| ≤ 1)
    (A : ℝ → ℝ) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    pairIncrement A K v y b = updatedPair A K v y b - updatedPair A K v y 0 := by
  let z := ∫ s, v s
  let L := fun s => ∫ t, v t * K s t
  let Q := ∫ s, v s * L s
  let V := ∫ s, v s * K s y
  have hi : Integrable (fun s => v s * K s y) volume :=
    hv.mul_bdd (c := 1) (hk.comp (measurable_id.prodMk
      (measurable_const (a := y)))).aestronglyMeasurable
      (.of_forall fun s => (Real.norm_eq_abs _).le.trans (hK s y))
  have hj : Integrable (fun s => v s * K y s) volume :=
    hv.mul_bdd (c := 1) (hk.comp ((measurable_const (a := y)).prodMk
      measurable_id)).aestronglyMeasurable
      (.of_forall fun s => (Real.norm_eq_abs _).le.trans (hK y s))
  have hl : Measurable L :=
    (((hm.comp measurable_snd).mul hk).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hq : Integrable (fun s => v s * L s) volume := by
    apply hv.mul_bdd (c := z) hl.aestronglyMeasurable
    filter_upwards with s
    refine norm_integral_le_of_norm_le hv (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hv₀ t)]
    exact mul_le_of_le_one_right (hv₀ t) (hK s t)
  have h₁ : avg v (fun s => avg v (K s)) = Q/z/z := by
    unfold avg Q L z
    simp_rw [← mul_div_assoc,integral_div]
  have h₂ : avg v (fun s => (K s y + K y s)/2) = (V + L y)/2/z := by
    unfold avg V L z
    simp_rw [← mul_div_assoc,mul_add,integral_div,integral_add hi hj]
  have he (d : ℝ) : updatedPair A K v y d =
      A (z+d) * ((Q + d*V + d*(L y + d*K y y))/(z+d)^2) := by
    have heq (s) : v s * readAtom v y d (K s) = v s * L s + d*(v s * K s y) := by
      unfold readAtom L
      ring
    unfold updatedPair
    dsimp only
    rw [readAtom]
    simp_rw [heq,integral_add hq (hi.const_mul d),integral_const_mul]
    rfl
  have hz' : 0 < z := hz
  have hp := add_pos_of_pos_of_nonneg hz' hb
  have hr : 0 < 1+b/z := by positivity
  rw [pairIncrement,h₁,h₂,insertion,ite_eq_right hz.ne',he,he]
  change A (z+b) * mix (Q/z/z) ((V+L y)/2/z) (K y y) (b/z) - A z*(Q/z/z) = _
  simp only [zero_mul,add_zero,mix]
  field_simp
  ring

/-- The same full-measure set works for every incoming location and size. -/
theorem physicalJump_identity {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
    {a h α : ℝ} (H : Paths.PathData P F α μ X u) (ha : 0 < a) (hh : a ≤ h)
    (γ k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) (A : ℝ → ℝ)
    {K : ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry K)) (hK : ∀ s t, |K s t| ≤ 1) :
    let w := weight h k x
    ∀ᵐ p ∂stopped P (shapeStop X u a (α*γ) n T t), ∀ y b : ℝ, 0 ≤ b →
      let v := fun r => w r * leftField u p r
      physicalJump u w A K ((p,y),b) =
        updatedPair A K v y (w y * b) - updatedPair A K v y 0 := by
  intro w
  have ht := ha.trans_le hh
  have hw := weight_measurable ht k x
  have hw₀ := weight_nonneg ht k x
  have hz := (shape_coefficients H ha hh (α*γ) k x hn T t).1
  obtain ⟨_,B,_,_,hb⟩ := weight_window ha hh |x| k
  filter_upwards [hz,stopped_L1 H _] with p hp hi
  intro y b hpos v
  have hv : Integrable v volume := by
    refine (hi.mul_bdd (c := B) hw.aestronglyMeasurable ?_).congr
      (.of_forall fun _ => mul_comm ..)
    filter_upwards with r
    rw [Real.norm_of_nonneg (hw₀ r)]
    exact (hb h ⟨hh,le_rfl⟩ x le_rfl r).2
  have hm : Measurable v := hw.mul ((measurable_leftField H.predictable).comp
    ((measurable_const (a := p)).prodMk measurable_id))
  exact pairIncrement_identity hv hm (fun s => mul_nonneg (hw₀ s) (NNReal.coe_nonneg _))
    hp hk hK A y (mul_nonneg (hw₀ y) hpos)

end Unified.Theory09
