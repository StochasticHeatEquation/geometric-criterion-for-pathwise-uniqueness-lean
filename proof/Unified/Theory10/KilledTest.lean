import Unified.Theory10.Occupation
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10


namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

theorem live_iff (q : Lag) (w : Traj) :
    w ∈ V.live q ↔ ∀ s ≤ q.1.toNNReal, q.2 + w s ∈ V.V := by
  constructor
  · intro h s hs
    by_cases hd : q.1.toNNReal = 0
    · rw [hd,nonpos_iff_eq_zero] at hs
      subst s
      simpa using h (⟨0,by simp⟩ : Icc (0:ℝ≥0) 1)
    have hi : s / q.1.toNNReal ∈ Icc (0:ℝ≥0) 1 :=
      ⟨bot_le,(div_le_one (pos_of_ne_zero hd)).mpr hs⟩
    simpa only [div_mul_cancel₀ _ hd] using h (⟨_,hi⟩ : Icc (0:ℝ≥0) 1)
  intro h (r : Icc (0:ℝ≥0) 1)
  exact h _ (mul_le_of_le_one_left (by positivity) r.property.2)

def test (S : ℝ≥0) (φ : ℝ → ℝ) (p : ℝ≥0 × ℝ) :=
  if p.1 = S then V.V.indicator φ p.2 else
    if p.1 < S then ∫ x, φ x ∂V.trans W (lag p S) else 0

variable {φ : ℝ → ℝ} {B : ℝ} {S : ℝ≥0}

theorem test_meas (S : ℝ≥0) (hφ : Measurable φ) : Measurable (V.test W S φ) := by
  have hm : Measurable (fun p : ℝ≥0 × ℝ => lag p S) := by unfold lag; fun_prop
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((hφ.indicator V.opened.measurableSet).comp measurable_snd)
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      ((hφ.stronglyMeasurable.integral_kernel (κ := V.trans W)).measurable.comp hm)
      measurable_const)

theorem test_bound (S : ℝ≥0) (hB : ∀ x, ‖φ x‖ ≤ B)
    (p : ℝ≥0 × ℝ) : ‖V.test W S φ p‖ ≤ B := by
  have hb := (norm_nonneg _).trans (hB 0)
  unfold test
  split
  · by_cases h : p.2 ∈ V.V
    · rw [indicator_of_mem h]; exact hB _
    rw [indicator_of_notMem h,norm_zero]; exact hb
  split
  · have h : V.trans W (lag p S) univ ≤ 1 := by
      rw [V.trans_eval W _ MeasurableSet.univ]
      exact prob_le_one
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hB)).trans
      (mul_le_of_le_one_right hb ((ENNReal.toReal_mono (by simp) h).trans_eq ENNReal.toReal_one))
  rw [norm_zero]
  exact hb

theorem integrate_row {μ : Measure ℝ} {k : ℝ → ℝ} (hk : Measurable k) (hn : ∀ x, 0 ≤ k x)
    (he : volume.withDensity (fun x => ‖k x‖ₑ) = μ) (φ : ℝ → ℝ) :
    (∫ x, φ x ∂μ) = ∫ x, k x * φ x := by
  rw [← he,integral_withDensity_eq_integral_toReal_smul hk.eNorm
    (ae_of_all _ fun _ => eNorm_lt_top) φ]
  apply integral_congr_ae
  filter_upwards with x
  simp only [toReal_eNorm,Real.norm_of_nonneg (hn _),smul_eq_mul]

theorem row_meas_comp {X : Type*} [MeasurableSpace X] (k : Lag → ℝ → ℝ)
    (hk : Measurable (Function.uncurry k)) {f : X → Lag} {g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => k (f x) (g x)) :=
  hk.comp (hf.prodMk hg)

theorem density_row (q : Lag) : Measurable (V.density W q) := by
  have hh : Measurable (fun x => heatKernel q.1 (q.2-x)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_const) _ measurable_const
    fun_prop
  exact hh.mul (V.weight_row W q).ennreal_toReal

include bm in
theorem test_density {p : ℝ≥0 × ℝ} (hp : p.1 < S) (φ : ℝ → ℝ) :
    V.test W S φ p = ∫ x, V.density W (lag p S) x * φ x := by
  have h : 0 < (lag p S).1 := sub_pos.mpr (NNReal.coe_lt_coe.mpr hp)
  rw [test,ite_eq_right hp.ne,ite_eq_left hp]
  exact integrate_row (V.density_row W (lag p S)) (V.density_nonneg W (lag p S))
    (V.density_law W bm (lag p S) h) φ

end Window
end Unified.Theory10
