import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the distribution itself. No pointwise derivative of a stochastic
expectation and no passage from a.e. representatives to all scales. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Unified.QuantZoom

def pairing (I G : ℝ → ℝ) (τ : ℝ) (φ : ℝ → ℝ) (h : ℝ) :=
  ((1+τ) * φ h + h * deriv φ h) * I h - (h * φ h) * G h

/-- Distributional test on (0,∞) against a compact smooth function supported
below or at 2.  The endpoints have Lebesgue measure zero. -/
def DriftTests (I G : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioi 0) →
    (∃ r : ℝ, 0 < r ∧ tsupport φ ⊆ Icc r 2) →
    (∀ h : ℝ, 0 ≤ φ h) →
      IntegrableOn (pairing I G τ φ) (Ioo 0 2) ∧
      (∫ h in Ioo (0:ℝ) 2, pairing I G τ φ h) ≤ 0

private def ramp (d h : ℝ) := Real.smoothTransition ((h-d)/d)

private theorem ramp_smooth (d : ℝ) : ContDiff ℝ ∞ (ramp d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

private theorem ramp_zero {d h : ℝ} (hd : 0 < d) (hh : h ≤ d) : ramp d h = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hd.le)

private theorem ramp_one {d h : ℝ} (hd : 0 < d) (hh : 2*d ≤ h) : ramp d h = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

private theorem ramp_deriv {d : ℝ} (hd : 0 < d) (h : ℝ) : 0 ≤ deriv (ramp d) h :=
  Monotone.deriv_nonneg (show Monotone (ramp d) from fun _ _ e =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right e _) hd.le))

private theorem ramp_mass {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    IntegrableOn (deriv (ramp d)) (Ioo 0 2) ∧
    (∫ h in Ioo (0:ℝ) 2, deriv (ramp d) h) = 1 := by
  have c := (ramp_smooth d).continuous_deriv (by simp)
  refine ⟨c.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2 by norm_num),
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (ramp_smooth d).differentiable (by simp) t) (c.intervalIntegrable _ _),
    ramp_one hd (by linarith : 2*d ≤ 2),ramp_zero hd hd.le,sub_zero]

private def cut (ε τ h : ℝ) :=
  (ramp (ε/2) h - ramp 1 h) * h ^ (-τ-1)

private theorem cut_ok {ε : ℝ} (hp : 0 < ε) (he : ε < 1) (τ : ℝ) :
    ContDiffOn ℝ ∞ (cut ε τ) (Ioi 0) ∧
    tsupport (cut ε τ) ⊆ Icc (ε/2) 2 ∧
    (∀ h, 0 ≤ cut ε τ h) ∧
    ∀ h : ℝ, 0 < h → h * cut ε τ h ≤ h ^ (-τ) := by
  have h0 {h : ℝ} (hh : h ≤ ε/2) : cut ε τ h = 0 := by
    rw [cut,ramp_zero (half_pos hp) hh,ramp_zero zero_lt_one (by linarith),sub_self,zero_mul]
  have h2 {h : ℝ} (hh : 2 ≤ h) : cut ε τ h = 0 := by
    rw [cut,ramp_one (half_pos hp) (by linarith),ramp_one zero_lt_one (by linarith),sub_self,
      zero_mul]
  refine ⟨((ramp_smooth (ε/2)).sub (ramp_smooth 1)).contDiffOn.mul
    (contDiffOn_id.rpow_const_of_ne fun _ hx => ne_of_gt hx),?_,?_,?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro h hh
    exact ⟨le_of_not_ge (fun l => hh (h0 l)),le_of_not_ge (fun l => hh (h2 l))⟩
  · intro h
    rcases le_or_gt h (ε/2) with l|l
    · exact (h0 l).ge
    have t := (half_pos hp).trans l
    refine mul_nonneg (sub_nonneg.mpr ?_) (Real.rpow_nonneg t.le _)
    rcases le_or_gt h 1 with b|b
    · rw [ramp_zero zero_lt_one b]
      exact Real.smoothTransition.nonneg _
    rw [ramp_one (half_pos hp) (by linarith : 2*(ε/2) ≤ h)]
    exact Real.smoothTransition.le_one _
  intro h ht
  have hi : ramp (ε/2) h - ramp 1 h ≤ 1 :=
    (sub_le_self _ (show 0 ≤ ramp 1 h from Real.smoothTransition.nonneg _)).trans
      (Real.smoothTransition.le_one _)
  rw [cut,mul_left_comm,Real.rpow_sub_one ht.ne',mul_div_cancel₀ _ ht.ne']
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hi

private theorem cut_deriv (ε τ : ℝ) {h : ℝ} (ht : 0 < h) :
    (1+τ) * cut ε τ h + h * deriv (cut ε τ) h =
      (deriv (ramp (ε/2)) h - deriv (ramp 1) h) * h ^ (-τ) := by
  have d := (((ramp_smooth (ε/2)).differentiable (by simp) h).hasDerivAt.sub
    ((ramp_smooth 1).differentiable (by simp) h).hasDerivAt).mul
      (Real.hasDerivAt_rpow_const (p := -τ-1) (Or.inl ht.ne'))
  have hd : deriv (cut ε τ) h =
      (deriv (ramp (ε/2)) h - deriv (ramp 1) h) * h ^ (-τ-1) +
      (ramp (ε/2) h - ramp 1 h) * ((-τ-1) * h ^ (-τ-1-1)) := d.deriv
  rw [hd,cut,Real.rpow_sub_one ht.ne' (-τ-1),Real.rpow_sub_one ht.ne' (-τ)]
  field_simp
  ring

private theorem cut_lower {I G : ℝ → ℝ} {c B C ρ τ ε : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < ρ) (lt : ρ < τ)
    (hp : 0 < ε) (he : ε < 1)
    (low : ∀ h ∈ Ioo (0:ℝ) 2, c * h ^ ρ ≤ I h)
    (up : ∀ h ∈ Ioo (0:ℝ) 2, I h ≤ B)
    (src : ∀ h ∈ Ioo (0:ℝ) 2, G h ≤ C)
    (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 2) :
    c * ε ^ (ρ-τ) * deriv (ramp (ε/2)) h - B * deriv (ramp 1) h -
      C * h ^ (-τ) ≤ pairing I G τ (cut ε τ) h := by
  have ht := hh.1
  have np := Real.rpow_nonneg ht.le (-τ)
  have left : c * ε ^ (ρ-τ) * deriv (ramp (ε/2)) h ≤
      (I h * h ^ (-τ)) * deriv (ramp (ε/2)) h := by
    rcases le_or_gt h ε with l|l
    · apply mul_le_mul_of_nonneg_right _ (ramp_deriv (half_pos hp) h)
      calc
        _ ≤ c * h ^ (ρ-τ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht l (sub_nonpos.mpr lt.le)) hc.le
        _ = c * h ^ ρ * h ^ (-τ) := by rw [sub_eq_add_neg,Real.rpow_add ht,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (low h hh) np
    have e : ramp (ε/2) =ᶠ[𝓝 h] fun _ => 1 :=
      (lt_mem_nhds l).mono fun t ht' => ramp_one (half_pos hp) (by linarith)
    simp [e.deriv_eq]
  have right : I h * h ^ (-τ) * deriv (ramp 1) h ≤ B * deriv (ramp 1) h := by
    rcases le_or_gt 1 h with l|l
    · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (up h hh) np).trans
        (mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos l
          (neg_nonpos.mpr (hr.trans lt).le)))) (ramp_deriv zero_lt_one h)
    have e : ramp 1 =ᶠ[𝓝 h] fun _ => 0 :=
      (gt_mem_nhds l).mono fun _ ht' => ramp_zero zero_lt_one ht'.le
    simp [e.deriv_eq]
  have test := cut_ok hp he τ
  rw [pairing,cut_deriv _ _ ht]
  refine sub_le_sub ((sub_le_sub left right).trans_eq (by ring)) ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (src h hh)
    (mul_nonneg ht.le (test.2.2.1 h)) |>.trans
      (mul_le_mul_of_nonneg_right (test.2.2.2 h ht) hC)

/-- A lower power bound for the physical test forces ρ ≥ τ. This avoids
any extra regularity of I as a function of scale. -/
theorem exponent_of_drift {I G : ℝ → ℝ} {c B C ρ τ : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < ρ) (hu : τ < 1)
    (low : ∀ h ∈ Ioo (0:ℝ) 2, c * h ^ ρ ≤ I h)
    (up : ∀ h ∈ Ioo (0:ℝ) 2, I h ≤ B)
    (src : ∀ h ∈ Ioo (0:ℝ) 2, G h ≤ C)
    (dist : DriftTests I G τ) : τ ≤ ρ := by
  by_contra! lt
  let M := ∫ h in Ioo (0:ℝ) 2, h ^ (-τ)
  have i : IntegrableOn (fun h : ℝ => h ^ (-τ)) (Ioo 0 2) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr (by linarith)
  have t := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr lt)
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one) : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hp,he,big⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
    (near.and (t.eventually (eventually_gt_atTop ((B + C*M)/c))))).exists
  change (B + C*M)/c < ε ^ (ρ-τ) at big
  obtain ⟨hd,hs,hn,_⟩ := cut_ok hp he τ
  obtain ⟨j,test⟩ := dist _ hd ⟨_,half_pos hp,hs⟩ hn
  obtain ⟨i₁,m₁⟩ := ramp_mass (half_pos hp) (by linarith : ε/2 ≤ 1)
  obtain ⟨i₂,m₂⟩ := ramp_mass zero_lt_one le_rfl
  have bad : (∫ h in Ioo (0:ℝ) 2,
      c * ε ^ (ρ-τ) * deriv (ramp (ε/2)) h - B * deriv (ramp 1) h -
        C * h ^ (-τ)) ≤ 0 := by
    refine le_trans (setIntegral_mono_on ?_ j measurableSet_Ioo
      (cut_lower hc hB hC hr lt hp he low up src)) test
    exact ((i₁.integrable.const_mul (c * ε ^ (ρ-τ))).sub' (i₂.integrable.const_mul B)).sub'
      (i.integrable.const_mul C)
  rw [integral_sub ((i₁.integrable.const_mul (c * ε ^ (ρ-τ))).sub' (i₂.integrable.const_mul B))
    (i.integrable.const_mul C), integral_sub (i₁.integrable.const_mul (c * ε ^ (ρ-τ)))
    (i₂.integrable.const_mul B),integral_const_mul,integral_const_mul,integral_const_mul,m₁,m₂]
    at bad
  unfold M at big
  linarith only [(div_lt_iff₀ hc).mp big,bad]

end Unified.QuantZoom
