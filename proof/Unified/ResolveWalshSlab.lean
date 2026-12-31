import Unified.TailWalsh

/-! Conditional Gaussian moment generating function on a slab. Push the
past coefficient vector and future rectangle noises to their product law,
then integrate the centered exponential with deterministic coefficients. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian.WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} (W : WhiteNoise P F) (a : ElementarySlab P F s)

def gram {n : ℕ} (D : Fin n → NoiseSet) (b : Fin n → ℝ) :=
  ∑ i, ∑ j, b i * b j * volume.real ((D i).carrier ∩ (D j).carrier)

lemma gram_meas {n : ℕ} (D : Fin n → NoiseSet) : Measurable (gram D) := by
  unfold gram
  fun_prop

def rects (t : ℝ≥0) (i : Fin a.count) := (a.cell i).rectangle s t
def cost (t : ℝ≥0) (ω : Ω) := gram (rects a t) (fun i => a.coeff i ω)

omit [IsProbabilityMeasure P] in
lemma cost_meas (t : ℝ≥0) : Measurable[F s] (cost a t) :=
  (gram_meas _).comp (by let : MeasurableSpace Ω := F s; exact Measurable.of_eval a.measurable)

include W in
lemma cost_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ cost a t ω := by
  obtain ⟨v,hv,_⟩ := W.gaussian a.count (rects a t) (fun i => a.coeff i ω)
  exact v.val_nonneg.trans_eq hv

def posExp (x : ℝ) := ENNReal.ofReal (Real.exp x)

lemma posExp_add (x y : ℝ) : posExp (x+y) = posExp x * posExp y := by
  rw [posExp,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le];rfl

theorem fixed_mgf {n : ℕ} (D : Fin n → NoiseSet) (b : Fin n → ℝ) (l : ℝ) :
    (∫⁻ ω, posExp (l * (∑ i, b i * W.value (D i) ω) - l^2 * gram D b / 2) ∂P) = 1 := by
  let X := fun ω => ∑ i, b i * W.value (D i) ω
  obtain ⟨v,hv,hlaw⟩ := W.gaussian n D b
  have hm : Measurable X := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (W.measurable (D i))
  have he := mgf_gaussianReal (show HasLaw X (gaussianReal 0 v) P from
    ⟨hm.aemeasurable,hlaw⟩) l
  have hi := mgf_pos_iff.mp (he.symm ▸ Real.exp_pos _ : 0 < mgf X P l)
  change (∫⁻ ω, posExp (l * X ω - l^2 * gram D b / 2) ∂P) = 1
  simp_rw [sub_eq_add_neg,posExp_add]
  unfold posExp
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  unfold mgf at he
  rw [he,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show (v : ℝ) = gram D b from hv]
  ring_nf
  simp

lemma noise_meas (t : ℝ≥0) : Measurable[futureNoise W.value s]
    (fun ω i => W.value (rects a t i) ω) := by
  let : MeasurableSpace Ω := futureNoise W.value s
  refine Measurable.of_eval fun i => Measurable.of_comap_le ?_
  exact le_iSup (fun A : {A : NoiseSet // ∀ p ∈ A.carrier, (s:ℝ) < p.1} =>
    MeasurableSpace.comap (W.value A.val) inferInstance)
    ⟨rects (m:=m) a t i,fun _ h => h.1.1⟩

theorem slab (t : ℝ≥0) {Z : Ω → ℝ≥0∞} {l : Ω → ℝ} (hZ : Measurable[F s] Z)
    (hl : Measurable[F s] l) :
    (∫⁻ ω, Z ω * posExp (l ω * a.integral W t ω - (l ω)^2 * cost a t ω / 2) ∂P)
      = ∫⁻ ω, Z ω ∂P := by
  let U := fun ω => (Z ω, l ω, fun i => a.coeff i ω)
  let V := fun ω i => W.value (rects a t i) ω
  have hu : Measurable[F s] U :=
    hZ.prodMk (hl.prodMk (by let : MeasurableSpace Ω := F s; exact Measurable.of_eval a.measurable))
  have hv : Measurable V := Measurable.of_eval fun i => W.measurable _
  have hi : IndepFun U V P :=
    indep_of_indep_of_le (W.future s) hu.comap_le (noise_meas W a t).comap_le
  have hu' := hu.mono (F.le s) le_rfl
  let J := fun (p : ℝ≥0∞ × ℝ × (Fin a.count → ℝ)) (v : Fin a.count → ℝ) =>
    p.1 * posExp (p.2.1 * (∑ i, p.2.2 i * v i) - p.2.1^2 * gram (rects a t) p.2.2 / 2)
  have hj : Measurable (Function.uncurry J) := by
    have hg := gram_meas (rects a t)
    unfold Function.uncurry J posExp
    fun_prop
  change (∫⁻ ω, Function.uncurry J (U ω,V ω) ∂P) = _
  rw [← lintegral_map hj (hu'.prodMk hv),
    hi.map_prod_eq_prod_map_map hu'.aemeasurable hv.aemeasurable,
    lintegral_prod _ hj.aemeasurable]
  have he (p) : (∫⁻ v, J p v ∂P.map V) = p.1 := by
    have hJ : Measurable (J p) := hj.comp measurable_prodMk_left
    rw [lintegral_map hJ hv]
    unfold J V
    rw [lintegral_const_mul, fixed_mgf, mul_one]
    unfold posExp
    have hh := W.measurable
    fun_prop
  simp only [Function.uncurry,he]
  exact lintegral_map measurable_fst hu'

end Unified.Gaussian.WalshExp
#print axioms Unified.Gaussian.WalshExp.slab
