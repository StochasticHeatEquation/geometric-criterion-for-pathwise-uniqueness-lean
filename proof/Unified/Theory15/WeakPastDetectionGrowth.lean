import Unified.Theory15.WeakPastDetectionActual
import Unified.Local17.FixedTailWindow

/-! Real ratios from a one-step drift, with the remainder charged to
the eigenfunction. This gives a bound for the main weight also at
the endpoint rho = 1/2. No strict spectral radius is assumed here. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local17.Physical
universe v
variable {K : Law} {α γ b k ρ q J C : ℝ}

/-- The induction starts on the whole compact interval [b,1].
Its comparison constant works for every real ratio in (0,1]. -/
theorem boundary_ratio_iteration {R : ℝ → FM → ℝ} {W : FM → ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hp : 0 ≤ ρ)
    (hq : 0 ≤ q) (less : q < b^ρ) (hc : 0 ≤ C)
    (nw : ∀ μ, 0 ≤ W μ)
    (short : ∀ s ∈ Icc b 1, ∀ μ, R s μ ≤ C * W μ)
    (step : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, R (s*b) μ ≤ q * R s μ + J * s^ρ * W μ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, R s μ ≤ A * s^ρ * W μ := by
  let A := max (C / b^ρ) (J / (b^ρ - q))
  have pos : 0 < b^ρ := Real.rpow_pos_of_pos hb.1 _
  have bound : C ≤ A*b^ρ := (div_le_iff₀ pos).mp (le_max_left _ _)
  have ha : 0 ≤ A := (div_nonneg hc pos.le).trans (le_max_left _ _)
  have inc : q*A + J ≤ A*b^ρ := by
    have sub : J ≤ A * (b^ρ-q) :=
      (div_le_iff₀ (sub_pos.mpr less)).mp (le_max_right _ _)
    nlinarith
  have run (n : ℕ) : ∀ s ∈ Ioc (0:ℝ) 1, b^n ≤ s → ∀ μ, R s μ ≤ A * s^ρ * W μ := by
    induction n with
    | zero =>
      intro s hs le μ
      rw [pow_zero] at le
      have big := hb.2.le.trans le
      exact (short s ⟨big,hs.2⟩ μ).trans (mul_le_mul_of_nonneg_right
        (bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le big hp) ha)) (nw μ))
    | succ n ih =>
      intro s hs le μ
      rcases le_total b s with big|small
      · exact (short s ⟨big,hs.2⟩ μ).trans (mul_le_mul_of_nonneg_right
          (bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le big hp) ha)) (nw μ))
      let t := s/b
      have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hs.1 hb.1,(div_le_one hb.1).mpr small⟩
      have eq : s = t*b := (div_mul_cancel₀ s hb.1.ne').symm
      have low : b^n ≤ t := (le_div_iff₀ hb.1).mpr (by rwa [← pow_succ])
      rw [eq,Real.mul_rpow ht.1.le hb.1.le]
      refine (step t ht μ).trans ?_
      calc
        _ ≤ q * (A * t^ρ * W μ) + J * t^ρ * W μ :=
          add_le_add (mul_le_mul_of_nonneg_left (ih t ht low μ) hq) le_rfl
        _ = (q*A + J) * t^ρ * W μ := by ring
        _ ≤ (A*b^ρ) * t^ρ * W μ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right inc (Real.rpow_nonneg ht.1.le _)) (nw μ)
        _ = _ := by ring
  refine ⟨A,ha,fun s hs μ => ?_⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hs.1 hb.2
  exact run n s hs hn.le μ

theorem boundary_wide_nonneg (μ : FM) : 0 ≤ wide μ :=
  CriticalGeometry.wideNonneg μ 128

set_option maxHeartbeats 2200000 in
theorem actual_boundary_main_weight (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (hp : ρ ∈ Icc (0:ℝ) (1/2)) {Φ : FM → ℝ}
    (mf : Measurable Φ) (dom : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (low : positiveBoxes Φ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s Φ μ = s^ρ * Φ μ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) s wide μ ≤ A * s^ρ * wide μ := by
  let k := powerIndex α γ
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have bp : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,bi.2.le⟩
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have z := actual_scaling actual
  have one : unitMean K := fun μ => (unit μ).2.2
  have ini : ∀ μ, K 0 μ = Measure.dirac μ := fun μ => (unit μ).1
  have sem (t s : ℝ≥0) : K s ∘ₖ K t = K (t+s) := by
    ext μ E he
    rw [Kernel.comp_apply,(unit μ).2.1 t s]
  have sl := scale_law z sem
  have law := heat_of_unit z one ini
  obtain ⟨_,hc,tail⟩ := actual_tail26 actual
  have hk : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 1/2).trans (power_half actual)
  obtain ⟨C,Cn,short⟩ := window_of_tail_means law (narrow_of_unit z one ini) sl bi hk hc
    (tail26_short (tail b bi))
  obtain ⟨L,hl,off⟩ := boundary_drift_of_local_survival actual hb surv
  obtain ⟨a,ha,pos⟩ := low L hl
  let J := (C * L^(1/4:ℝ))/a
  let q := b * Real.sqrt b
  have hj : 0 ≤ J := div_nonneg (mul_nonneg Cn (Real.rpow_nonneg hl.le _)) ha.le
  have hq : 0 ≤ q := mul_nonneg hb.1.le (Real.sqrt_nonneg _)
  have less : q < b^ρ := by
    have h := mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hb.1) bi.2
    refine h.trans_le ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hb.1 bi.2.le hp.2
  have mw : Measurable wide := by
    rw [← restore_V]
    exact restore_meas (measurable_weight my mz (1/4) 8)
  have split (μ : FM) : act (full K k b) wide μ ≤ q*wide μ + J*Φ μ := by
    rw [full_read mw]
    by_cases inside : μ ∈ lateBox L
    · have up : wide μ ≤ L^(1/4:ℝ) := by
        have hn := tail_nonneg μ 1
        exact (mul_le_of_le_one_right (Real.rpow_nonneg (tail_nonneg μ 128) (1/4))
          (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hn)
            (by norm_num : (-8:ℝ) ≤ 0))).trans
          (Real.rpow_le_rpow (tail_nonneg μ _) inside.1 (by norm_num))
      refine le_add_of_nonneg_of_le (mul_nonneg hq (boundary_wide_nonneg μ)) ?_
      exact (short b ⟨le_rfl,bi.2.le⟩ μ).trans ((mul_le_mul_of_nonneg_left up Cn).trans
        (((div_mul_cancel₀ (C * L^(1/4:ℝ)) ha.ne').symm.le).trans
          (mul_le_mul_of_nonneg_left (pos μ ⟨inside.2,inside.1⟩) hj)))
    exact le_add_of_le_of_nonneg (off μ inside) (mul_nonneg hj (dom μ).1)
  have step (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
      readQ K focus k (s*b) wide μ ≤ q * readQ K focus k s wide μ + J * s^ρ * wide μ := by
    have sb : s*b ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hs.1 bp.1,
      (mul_le_of_le_one_right hs.1.le bp.2).trans hs.2⟩
    let Q := full K k s μ
    have i : Integrable wide ((full K k b ∘ₖ full K k s) μ) := by
      rw [sl s hs b bp]
      exact wide_integrable sb.1 μ (law _ sb μ) k
    have iw := wide_integrable hs.1 μ (law s hs μ) k
    have ip : Integrable Φ Q := iw.mono_nonneg mf.aestronglyMeasurable
      (ae_of_all _ fun ν => (dom ν).1) (ae_of_all _ fun ν => (dom ν).2)
    have h : act (full K k s) (act (full K k b) wide) μ ≤
        ∫ ν, q*wide ν + J*Φ ν ∂Q :=
      integral_mono i.integral_comp ((iw.const_mul q).add (ip.const_mul J)) split
    rw [integral_add (iw.const_mul q) (ip.const_mul J),integral_const_mul,
      integral_const_mul] at h
    change _ ≤ q * act (full K k s) wide μ + J * act (full K k s) Φ μ at h
    rw [full_read mw,full_read mf,eig s hs] at h
    rw [← full_read mw,← sl s hs b bp]
    refine (Kernel.integral_comp i).le.trans (h.trans ?_)
    rw [← mul_assoc J]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dom μ).2
      (mul_nonneg hj (Real.rpow_nonneg hs.1.le _)))
  exact boundary_ratio_iteration bi hp.1 hq less Cn boundary_wide_nonneg short step

/-- Ordinary powers of the killed kernel. The exponent and constants
are obtained from the all-ratios function in the hypotheses. -/
theorem boundary_growth_from_main (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (all : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) s wide μ ≤ C * s^ρ * wide μ) :
    ∀ n : ℕ, ∀ μ, (act (transition K (powerIndex α γ) b))^[n] V μ ≤ C * (b^ρ)^n * V μ := by
  let k := powerIndex α γ
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have sem (t s : ℝ≥0) : K s ∘ₖ K t = K (t+s) := by
    ext μ E he
    rw [Kernel.comp_apply,(unit μ).2.1 t s]
  have law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ := fun s hs μ => (starts μ).heat s hs
  have powers := wide_powers hb (fun μ => (unit μ).1) law (scale_law (actual_scaling actual) sem)
  intro n μ
  have hs : b^n ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hb.1 _,pow_le_one₀ hb.1.le hb.2.le⟩
  have h := all _ hs μ.val
  have e : (b^n)^ρ = (b^ρ)^n := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hb.1.le,
      mul_comm (n:ℝ),Real.rpow_mul hb.1.le,Real.rpow_natCast]
  rw [← powers n,← restore_V,full_iterate hb.1 (law b ⟨hb.1,hb.2.le⟩ 0),
    restoreZero_val,restoreZero_val,e] at h
  exact h

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_ratio_iteration
#print axioms Unified.Local17.Physical.boundary_ratio_iteration
#check @Unified.Local17.Physical.boundary_wide_nonneg
#print axioms Unified.Local17.Physical.boundary_wide_nonneg
#check @Unified.Local17.Physical.actual_boundary_main_weight
#print axioms Unified.Local17.Physical.actual_boundary_main_weight
#check @Unified.Local17.Physical.boundary_growth_from_main
#print axioms Unified.Local17.Physical.boundary_growth_from_main
