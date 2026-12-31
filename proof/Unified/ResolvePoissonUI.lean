import Unified.ResolvePoissonFinite
import Unified.BridgeCompensated
import Mathlib.MeasureTheory.Function.UniformIntegrable

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.Laplace

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem cost_finite (x : ℝ) : cost x ≠ ∞ :=
  ne_top_of_le_ne_top eNorm_ne_top (min_le_right ..)

theorem cost_mon {x y : ℝ} (h : |x| ≤ |y|) : cost x ≤ cost y := by
  have he : ‖x‖ₑ ≤ ‖y‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal h
  exact min_le_min (pow_le_pow_left he 2) he

theorem jump_sq_cost {x : ℝ} (hx : 0 ≤ x) : jump x ^ 2 ≤ (cost x).toReal := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal (cost_finite _), cost, ← ofReal_norm,
    Real.norm_eq_abs,abs_of_nonneg hx,← ENNReal.ofReal_pow hx]
  have h := jump_le_self x
  have hn := jump_nonneg hx
  exact le_min (ENNReal.ofReal_le_ofReal (by nlinarith))
    (ENNReal.ofReal_le_ofReal (by nlinarith [jump_le x]))

theorem twice_window (h : SimpleWindow a F g) : SimpleWindow a F (fun z => 2*g z) := by
  obtain ⟨A,hA⟩ := h.support
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨Measurable.mul measurable_const h.pred,⟨2*M,?_⟩,A,fun z hz => by simp [hA z hz]⟩
  intro z
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hM z) (by norm_num)

theorem cost_section (h : MarkedPredictable F g) (ω : Ω) :
    Measurable (fun p => cost (g (ω,p))) :=
  cost_cont.measurable.comp (h.measurable.comp (measurable_const.prodMk measurable_id))

theorem cost_int (h : MarkedPredictable F g) {ω : Ω} {t : ℝ≥0} (hf : spent a g ω t ≠ ∞) :
    IntegrableOn (fun p => (cost (g (ω,p))).toReal) (before t) (intensity a) :=
  (integrable_toReal_iff (cost_section h ω).aemeasurable
    (ae_of_all _ fun _ => cost_finite _)).mpr hf

theorem density_sq (h : SimpleWindow a F g) (hn : ∀ z, 0 ≤ g z) {t : ℝ≥0} {ω : Ω}
    (hf : spent a g ω t ≠ ∞) :
    (density a g (D.value g) t ω)^2 ≤ Real.exp (spent a g ω t).toReal *
      density a (fun z => 2*g z) (D.value (fun z => 2*g z)) t ω := by
  have hn' (z) : 0 ≤ 2*g z := mul_nonneg (by norm_num) (hn z)
  have h2 := twice_window h
  have he : 2 * (∫ p in before t, jump (g (ω,p)) ∂intensity a) -
      (∫ p in before t, jump (2*g (ω,p)) ∂intensity a) ≤ (spent a g ω t).toReal := by
    have hj : Integrable (fun p => jump (g (ω,p))) (intensity a) := section_int (jump_window h hn) ω
    have hj' : Integrable (fun p => jump (2*g (ω,p))) (intensity a) :=
      section_int (jump_window h2 hn') ω
    rw [← integral_const_mul,← integral_sub (hj.integrableOn.const_mul _) hj'.integrableOn]
    have hk : (spent a g ω t).toReal =
        ∫ p in before t, (cost (g (ω,p))).toReal ∂intensity a :=
      (integral_toReal (cost_section h.pred ω).aemeasurable
        (ae_of_all _ fun _ => lt_top_iff_ne_top.mpr (cost_finite _))).symm
    rw [hk]
    apply integral_mono ((hj.integrableOn.const_mul _).sub hj'.integrableOn) (cost_int h.pred hf)
    intro p
    refine le_trans (le_of_eq ?_) (jump_sq_cost (hn (ω,p)))
    simp only [Pi.sub_apply,jump,show -(2*g (ω,p)) = -g (ω,p) + -g (ω,p) by ring,Real.exp_add]
    ring
  rw [density_value D h hn,density_value D h2 hn',integral_const_mul,sq,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem ui_of_square {f v : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hm : ∀ n, Measurable (f n)) (hv : ∀ n, Integrable (v n) P)
    (hn : ∀ n ω, 0 ≤ v n ω) (he : ∀ n, (∫ ω, v n ω ∂P) = 1)
    (hs : ∀ n, ∀ᵐ ω ∂P, (f n ω)^2 ≤ M * v n ω) :
    UniformIntegrable f 1 P := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hm n).aestronglyMeasurable)
  intro δ hδ
  by_cases htop : δ = ∞
  · exact ⟨0,fun n => htop ▸ le_top⟩
  let ε := δ.toReal
  have hε' : 0 < (ε : ℝ) := ENNReal.toReal_pos hδ.ne' htop
  let C : ℝ≥0 := ⟨M/ε,by positivity⟩
  refine ⟨C,fun n => ?_⟩
  have hm' : MeasurableSet {x | C ≤ ‖f n x‖₊} := measurableSet_le measurable_const (hm n).nnNorm
  have hi := (hv n).const_mul (ε : ℝ)
  have hp (ω) : 0 ≤ (ε : ℝ) * v n ω := mul_nonneg hε'.le (hn n ω)
  refine le_trans (eLpNorm_mono_ae (g := fun ω => (ε : ℝ) * v n ω)
    ((hm n).indicator hm').aestronglyMeasurable ?_) ?_
  · filter_upwards [hs n] with ω hw
    rw [Real.norm_of_nonneg (hp ω)]
    by_cases hx : C ≤ ‖f n ω‖₊
    · rw [indicator_of_mem hx,Real.norm_eq_abs]
      have hcx : M / ε ≤ |f n ω| := by
        change (C : ℝ) ≤ ‖f n ω‖₊ at hx
        rw [← Real.norm_eq_abs]; exact hx
      have hpos := lt_of_lt_of_le (div_pos hM hε') hcx
      apply le_of_mul_le_mul_right _ hpos
      rw [← sq,sq_abs]
      exact hw.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ hε').mp hcx)
        (hn n ω)).trans (le_of_eq (by ring)))
    · rw [indicator_of_notMem hx,norm_zero]
      exact hp ω
  · rw [eLpNorm_one_eq_lintegral_eNorm hi.1]
    simp_rw [← ofReal_norm,Real.norm_of_nonneg (hp _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),integral_const_mul,he,mul_one,
      ENNReal.ofReal_toReal htop]

variable [F.IsComplete P]

theorem density_ui {u : ℕ → Ω × Point → ℝ} (h : ∀ n, SimpleWindow a F (u n))
    (hn : ∀ n z, 0 ≤ u n z) {t : ℝ≥0} {K : ℝ≥0∞} (hk : K ≠ ∞)
    (hc : ∀ n, ∀ᵐ ω ∂P, spent a (u n) ω t ≤ K) :
    UniformIntegrable (fun n => density a (u n) (D.value (u n)) t) 1 P := by
  let v := fun n z => 2 * u n z
  have hv (n) : SimpleWindow a F (v n) := twice_window (h n)
  have hn' (n z) : 0 ≤ v n z := mul_nonneg (by norm_num) (hn n z)
  refine ui_of_square (v := fun n => density a (v n) (D.value (v n)) t)
    (Real.exp_pos K.toReal) (fun n => (density_meas D (h n) t).mono (F.le t) le_rfl)
    (fun n => density_int D (hv n) (hn' n) t) (fun _ _ => (Real.exp_pos _).le) ?_ ?_
  · intro n
    simpa using finite_mean D (hv n) (hn' n) t MeasurableSet.univ
  · intro n
    filter_upwards [hc n] with ω hw
    exact (density_sq D (h n) (hn n) (ne_top_of_le_ne_top hk hw)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ENNReal.toReal_mono hk hw))
        (Real.exp_pos _).le)

end Unified.Stable.Laplace
