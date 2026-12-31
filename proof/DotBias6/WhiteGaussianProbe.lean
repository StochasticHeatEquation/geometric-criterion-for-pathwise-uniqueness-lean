import DotBias6.WhiteRatioIntegral
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X Y Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open Unified.Local16
variable {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

variable [IsProbabilityMeasure P]

theorem gaussian_from_probe {Y : Ω → ℝ} (hY : Measurable Y) (E : Set Ω)
    (v : ℝ≥0) (hm : ∀ a : ℝ, (∫⁻ ω in E, ENNReal.ofReal
      (exp (a * Y ω - a^2 * v / 2)) ∂P) = P E) :
    (P.restrict E).map Y = P E • gaussianReal 0 v := by
  let S := P E • gaussianReal 0 v
  have hs : IsFiniteMeasure S := Measure.smul_finite _ (measure_ne_top P E)
  have h0 : P.restrict E = 0 ↔ S = 0 := by
    rw [Measure.restrict_eq_zero,← Measure.measure_univ_eq_zero]
    simp [S]
  have he (a : ℝ) : (∫⁻ ω in E, ENNReal.ofReal (exp (a * Y ω)) ∂P) =
      P E * ENNReal.ofReal (exp (v * a^2 / 2)) := by
    rw [← hm a,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  have hi : integrableExpSet Y (P.restrict E) = univ := by
    apply eq_univ_of_forall
    intro a
    have hme : Measurable (fun ω => exp (a * Y ω)) := (hY.const_mul a).exp
    change Integrable (fun ω => exp (a * Y ω)) (P.restrict E)
    refine ⟨hme.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (exp_pos _).le),he a]
    exact ENNReal.mul_lt_top (measure_lt_top P E) ENNReal.ofReal_lt_top
  have hmg : mgf Y (P.restrict E) = mgf id S := by
    funext a
    unfold S mgf
    rw [integral_smul_measure,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => (exp_pos _).le) ((hY.const_mul a).exp.aestronglyMeasurable),
      he a,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
    change _ = (P E).toReal * mgf id (gaussianReal 0 v) a
    rw [mgf_id_gaussianReal]
    simp
  have heq : complexMGF Y (P.restrict E) = complexMGF id S := by
    funext z
    exact eqOn_complexMGF_of_mgf' hmg h0 (show z.re ∈ interior (integrableExpSet Y (P.restrict E))
      by rw [hi,interior_univ];exact mem_univ _)
  simpa only [Measure.map_id] using
    Measure.ext_of_complexMGF_eq hY.aemeasurable measurable_id.aemeasurable heq

#print axioms gaussian_from_probe
end DotBias6
