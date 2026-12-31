import Unified.LinearInputs16.Base
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

def coeff : ℝ := 1 / Real.sqrt Real.pi + 1 / Real.sqrt (2*Real.pi)
lemma coeff_pos : 0 < coeff := by unfold coeff; positivity

lemma far {x : ℝ} (hη : 0 < η) (hx : 1/η ≤ x) (z : ℝ) :
    heatKernel x z ≤ Real.sqrt η / Real.sqrt (2*Real.pi) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine (heatKernel_le_at_zero hx0 z).trans ?_
  simp only [heatKernel,ite_eq_left hx0,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
  rw [Real.sqrt_mul (by positivity),mul_inv_rev,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt ((inv_le_comm₀ hx0 hη).mpr (by simpa [one_div] using hx))

lemma split_heat (hη : 0 < η) (T s : ℝ≥0) (y : ℝ) :
    let d := (1/η).toNNReal
    ∀ᵐ p ∂(volume : Measure Plane), w η p * ‖A.atom T s y p‖ ^ 2 ≤
      w η (s,y) * (‖Conv.atom (s+d) s y p‖ ^ 2 +
        Real.sqrt η / Real.sqrt (2*Real.pi) * (w η (p-((s:ℝ),y)) *
          heatKernel (p.1-s) (p.2-y))) := by
  intro d
  filter_upwards [A.dom T s y,atom_ae T s y,atom_ae (s+d) s y] with p h he hd
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (wp _ _).le).trans ?_
  rw [he,hd,wsub η p (s,y),mul_comm (w _ (p-_)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (wp _ _).le
  have h0 := heatKernel_nonneg (p.1-s) (p.2-y)
  have h1 := (wp η (p-((s:ℝ),y))).le
  have h2 : 0 ≤ Real.sqrt η / Real.sqrt (2*Real.pi) := by positivity
  by_cases hh : (s:ℝ) < p.1 ∧ p.1 < (T:ℝ)
  · rw [ite_eq_left hh,← neg_sub p.2 y,heatKernel_neg,Real.norm_of_nonneg h0]
    by_cases hn : p.1 < ((s+d:ℝ≥0):ℝ)
    · rw [ite_eq_left (And.intro hh.1 hn),Real.norm_of_nonneg h0]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hh.1.le)))
    · apply le_add_of_nonneg_of_le (sq_nonneg _)
      have ht : 1/η ≤ p.1-s := by
        rw [NNReal.coe_add,show (d:ℝ) = 1/η from Real.coe_toNNReal _ (by positivity)] at hn
        linarith
      rw [sq,← mul_assoc,mul_comm _ (heatKernel _ _)]
      exact mul_le_mul_of_nonneg_right (far hη ht _) (by positivity)
  · rw [ite_eq_right hh,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact add_nonneg (sq_nonneg _) (by positivity)

lemma full_sq (Y : Space) : (∫⁻ p, ‖Y p‖ₑ ^ 2) = ‖Y‖ₑ ^ 2 := by
  rw [Lp.eNorm_def]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
    (Lp.memLp Y).aestronglyMeasurable).symm

lemma short_mass (hη : 0 < η) (s : ℝ≥0) (y : ℝ) :
    (∫⁻ p, ‖Conv.atom (s+(1/η).toNNReal) s y p‖ₑ ^ 2) =
      ENNReal.ofReal ((1 / Real.sqrt Real.pi) / Real.sqrt η) := by
  rw [full_sq,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),atom_norm_sq,NNReal.coe_add,
    Real.coe_toNNReal _ (by positivity),add_sub_cancel_left,one_div,Real.sqrt_inv]
  congr 1
  ring

theorem atom_discount (A : Heat) (hη : 0 < η) (T s : ℝ≥0) (y : ℝ) :
    cost T η (A.atom T s y) ≤ ENNReal.ofReal (coeff / Real.sqrt η) *
      ENNReal.ofReal (w η (s,y)) := by
  let q : Plane := (s,y)
  let d := (1/η).toNNReal
  let v := Real.sqrt η / Real.sqrt (2*Real.pi)
  have hv : 0 ≤ v := by unfold v; positivity
  let f := fun p : Plane => ‖Conv.atom (s+d) s y p‖ₑ ^ 2
  let g := fun p : Plane => ENNReal.ofReal v * k η (p-q)
  rw [cost_eq]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (w η q) * (f p + g p) := by
      refine (lintegral_mono' (time_le _) le_rfl).trans ?_
      apply lintegral_mono_ae
      filter_upwards [split_heat (A := A) hη T s y] with p h
      have h0 := heatKernel_nonneg (p.1-s) (p.2-y)
      have h1 := (wp η (p-q)).le
      have ha := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (wp _ _).le,ENNReal.ofReal_mul (wp _ _).le,
        ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hv (mul_nonneg h1 h0)),
        ENNReal.ofReal_mul hv,ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ofReal_norm] at ha
      exact ha
    _ = _ := by
      have hg : Measurable g := measurable_const.mul
        ((km η).comp (measurable_id.sub measurable_const))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ hg]
      unfold f d g
      have hm : (∫⁻ p, k η (p-q)) = ENNReal.ofReal (1/η) :=
        ((measurePreserving_sub_right volume q).lintegral_comp (km η)).trans (mass hη)
      rw [short_mass hη,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hm,
        ← ENNReal.ofReal_mul hv,← ENNReal.ofReal_add (by positivity) (by positivity),mul_comm]
      have he : v * (1/η) = (1/Real.sqrt (2*Real.pi))/Real.sqrt η := by
        unfold v
        field_simp
        nlinarith [Real.sq_sqrt hη.le]
      rw [he,← add_div]
      rfl

end Unified.LinearInputs16

