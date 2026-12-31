import DotBias6.QSquare
import DotBias6.QMart
import DotBias6.QBig
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem drift_cost (c : QCamp D Q R T) (w : QWindow a F R v g) :
    ∀ᵐ ω ∂Q, nBig D g ω < 1 → ∀ t, ENNReal.ofReal
      |D.value g t ω - cen D R (tiny g) t ω| ≤ riskQ a R g 1 ω := by
  filter_upwards [no_large c w] with ω hω hb t
  have hf := int_mu w.orig ω
  have hh := int_mu (tiny_window c w).tilt ω
  have hd := hh.sub hf
  rw [MarkedPRM.value,raw,cen,integral_congr_ae (ae_restrict_of_ae (hω hb)),
    show {q : Point | q.1 ≤ t} = before t from rfl,sub_sub_sub_cancel_left,
    ← integral_sub hh.integrableOn hf.integrableOn]
  refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hd.abs (ae_of_all _ fun _ => abs_nonneg _)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hd.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (tiny_cost c g (ω,p)).2.1

theorem tiny_doob [F.IsComplete P] (c : QCamp D Q R T) (w : QWindow a F R v g)
    (hv : v ≤ T) :
    Q {ω | ∃ t ≤ v, 1/4 < |cen D R (tiny g) t ω|} ≤
      (∫⁻ ω, riskQ a R g 1 ω ∂Q) / ENNReal.ofReal (1/4) ^ 2 := by
  letI := c.probability
  have hw := tiny_window c w
  have hs := cen_square c hw hv (tiny_bound g)
  have hi : Integrable (fun ω => ‖cen D R (tiny g) v ω‖^2) Q := by
    simpa only [Real.norm_eq_abs,sq_abs] using hs.1
  have he := conditional_doob (r := 0) (B := univ) MeasurableSet.univ
    (J := cen D R (tiny g)) (center_martingale c hw hv) (cen_cad c.ac D hw) hi
    (show (0:ℝ) < 1/4 by norm_num)
  simp only [univ_inter,mem_Icc,zero_le,true_and,Real.norm_eq_abs,sq_abs,
    Measure.restrict_univ,hs.2] at he
  refine he.trans (ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (tiny_cost c g (ω,p)).1

private theorem factor (x : ℝ≥0∞) :
    x + (x / ENNReal.ofReal (1/4)^2 + x / ENNReal.ofReal (1/4)) ≤ 400 * x := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat,
    one_div,div_eq_mul_inv,div_eq_mul_inv,ENNReal.inv_pow,inv_inv]
  apply le_trans (b := 21*x)
  · exact le_of_eq (by ring)
  · exact mul_le_mul_left (by norm_num) _

theorem finite_Q_tail [F.IsComplete P] (c : QCamp D Q R T) (w : QWindow a F R v g)
    (hv : v ≤ T) :
    Q {ω | ∃ t ≤ v, 1/2 < |D.value g t ω|} ≤
      400 * ∫⁻ ω, riskQ a R g 1 ω ∂Q := by
  have hr := (riskQ_meas a w.orig.pred c.pred 1).aemeasurable (μ := Q)
  have he := meas_ge_le_lintegral_div hr
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/4)).ne' ENNReal.ofReal_ne_top
  refine le_trans (measure_mono_ae ?_) ((measure_union_le ..).trans
    ((add_le_add (big_cost c w hv) ((measure_union_le ..).trans
      (add_le_add (tiny_doob c w hv) he))).trans (factor _)))
  filter_upwards [drift_cost c w] with ω hw
  rintro ⟨t,ht,h⟩
  by_cases hb : 1 ≤ nBig D g ω
  · exact Or.inl hb
  right
  by_cases hm : 1/4 < |cen D R (tiny g) t ω|
  · exact Or.inl ⟨t,ht,hm⟩
  right
  exact (ENNReal.ofReal_le_ofReal (by
    linarith [abs_sub_abs_le_abs_sub (D.value g t ω) (cen D R (tiny g) t ω)])).trans
      (hw (lt_of_not_ge hb) t)

#print axioms drift_cost
#print axioms tiny_doob
#print axioms finite_Q_tail
end DotBias6
