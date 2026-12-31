import Group12.Spectral
import Unified.DotTakeover.ShortRatios.Group12.ShortRatios

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Ratio
universe v
variable {K : Law} {α γ k b ρ r s M : ℝ} {F : State → ℝ}

lemma wide_m : Measurable wide := by
  rw [← restore_V]
  exact restore_meas (measurable_weight my mz (1/4) 8)

lemma wide_nn (μ : FM) : 0 ≤ wide μ := Unified.Theory06.Vague.v_nonneg μ

lemma hpow (hb : b ∈ Ioo (0:ℝ) 1) (n : ℕ) : b^n ∈ Ioc (0:ℝ) 1 :=
  ⟨pow_pos hb.1 n,pow_le_one₀ hb.1.le hb.2.le⟩

lemma split_ratio (hb : b ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) :
    ∃ n : ℕ, ∃ t ∈ Icc b 1, s = b^n * t := by
  have some : ∃ n : ℕ, b^(n+1) ≤ s := by
    obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2).eventually
      (gt_mem_nhds hs.1)).exists
    exact ⟨j,(pow_le_pow_of_le_one hb.1.le hb.2.le (Nat.le_succ j)).trans (le_of_lt hj)⟩
  let n := Nat.find some
  have l : b^(n+1) ≤ s := Nat.find_spec some
  have u : s ≤ b^n := by
    cases e : n with
    | zero => simpa using hs.2
    | succ j =>
      have small : j < Nat.find some := by change j < n; rw [e]; exact Nat.lt_succ_self _
      exact (lt_of_not_ge (Nat.find_min some small)).le
  refine ⟨n,s/b^n,⟨(le_div_iff₀ (pow_pos hb.1 n)).mpr ?_,
    (div_le_one (pow_pos hb.1 n)).mpr u⟩, (mul_div_cancel₀ s (pow_pos hb.1 n).ne').symm⟩
  rwa [← pow_succ']

lemma action_one (ini : ∀ μ, K 0 μ = Measure.dirac μ)
    {f : FM → ℝ} (mf : Measurable f) (k : ℝ) (μ : FM) :
    act (full K k 1) f μ = f μ := by
  rw [full_read mf]
  simp only [readQ,sub_self,Real.toNNReal_zero,ini,focus_one]
  exact integral_dirac' f μ mf.stronglyMeasurable

lemma compose {f : FM → ℝ} {c t : ℝ} (sem : scaleLaw K k)
    (hf : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable f (full K k s μ))
    (hc : c ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) (μ : FM) :
    Integrable (act (full K k t) f) (full K k c μ) ∧
    act (full K k c) (act (full K k t) f) μ = act (full K k (c*t)) f μ := by
  have i : Integrable f ((full K k t ∘ₖ full K k c) μ) := by
    rw [sem c hc t ht]
    exact hf _ ⟨mul_pos hc.1 ht.1,(mul_le_of_le_one_left ht.1.le hc.2).trans ht.2⟩ μ
  refine ⟨i.integral_comp,?_⟩
  rw [← sem c hc t ht]
  exact (Kernel.integral_comp i).symm

lemma short_wide (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex α γ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc b 1, ∀ μ,
      Integrable wide (full K k s μ) ∧ act (full K k s) wide μ ≤ C * wide μ := by
  obtain ⟨C,hc,sq⟩ := Unified.Local19.actual_short_squares actual hb
  refine ⟨Real.sqrt C,Real.sqrt_nonneg C,?_⟩
  intro s hs μ
  have a := Unified.Theory09.short_weight_mean hc sq hs μ
    (((actual_states actual).1 μ).heat s ⟨hb.1.trans_le hs.1,hs.2⟩)
  rw [restore_V] at a
  exact a

lemma wide_int (actual : actualLaw.{v} K α γ) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    Integrable wide (full K (powerIndex α γ) s μ) := by
  exact wide_integrable hs.1 μ (((actual_states actual).1 μ).heat _ hs) _

/-- Drift at the same b as the resolvent. Both small and large Z are covered. -/
theorem actual_off (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ region M,
      act (full K (powerIndex α γ) b) wide μ ≤ b^(3/2:ℝ) * wide μ := by
  let k := powerIndex α γ
  obtain ⟨starts,unit,_⟩ := actual_states actual
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have h : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have heat (μ : FM) := (starts μ).heat b ⟨hb.1,bi.2.le⟩
  have gate := gate_of_local (actual_scaling actual) (fun μ => (unit μ).2.2)
    (fun μ => (unit μ).1) h surv
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  obtain ⟨R,hr,big⟩ := large_drift bi heat (critical_scale hb (power_half actual)) (tail b bi)
  obtain ⟨M,hm,small⟩ := bounded_drift h heat gate hr (Real.rpow_pos_of_pos hb.1 (3/2:ℝ))
  refine ⟨M,hm,fun μ out => ?_⟩
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  by_cases z : μ = 0
  · rw [← restore_V,full_restored hb.1 (heat 0) mv,z]
    simp
  by_cases low : moment μ 1 ≤ R
  · let x : State := ⟨μ,z⟩
    have no : x ∉ box Y Z M := fun hx => out ⟨hx.2,hx.1⟩
    change act (full K k b) wide x.val ≤ b^(3/2:ℝ) * wide x.val
    rw [← restore_V,full_restored hb.1 (heat 0) mv,
      restoreZero_val,restoreZero_val]
    exact small x no low (1/4) ⟨by norm_num,by norm_num⟩ 8 (by norm_num)
  · have a := big μ (lt_of_not_ge low) (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨le_rfl,by norm_num⟩
    have e : rawWeight (1/4) 8 = wide :=
      (raw_restore (by norm_num : (0:ℝ) < 1/4) 8).symm.trans restore_V
    rw [e,Real.sqrt_eq_rpow] at a
    rw [full_read wide_m,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb.1,Real.rpow_one]
    exact a

lemma discrete_powers (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (lim : discreteLimit K (powerIndex α γ) b r (1/8) F) (n : ℕ) (μ : FM) :
    act (full K (powerIndex α γ) (b^n)) (restoreZero 0 F) μ =
      r^n * restoreZero 0 F μ := by
  have sem := ZoomAccess.scaleFromLaw actual (actual_scaling actual)
  have ini (ν) := ((actual_states actual).2.1 ν).1
  have heat := fun s hs ν => ((actual_states actual).1 ν).heat s hs
  have aux := lim
  obtain ⟨_,_,_,_,_,_,mf,_,e⟩ := aux
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,action_one ini mf]
  | succ n ih =>
    have c := full_comp lim sem heat _ (hpow hb n) b ⟨hb.1,hb.2.le⟩ μ
    have eq : act (full K (powerIndex α γ) b) (restoreZero 0 F) =
        fun ν => r * restoreZero 0 F ν := funext fun ν => (full_read mf b ν).trans (e ν)
    unfold act at ih
    rw [pow_succ,← c.2,eq,act,integral_const_mul,ih,pow_succ',mul_assoc]

lemma dom_restored (lim : discreteLimit K k b r (1/8) F) (μ : FM) :
    restoreZero 0 F μ ≤ wide μ := by
  by_cases z : μ = 0
  · rw [z,restoreZero_zero]
    exact wide_nn _
  let x : State := ⟨μ,z⟩
  obtain ⟨_,_,_,_,_,e,_⟩ := lim
  exact (restoreZero_val F x).le.trans ((e x).2.1.trans_eq (weight_formula x))

/-- Put the bounded-box contribution under an eigenfunction. -/
lemma affine (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : b^(3/2:ℝ) < r) (pos : positiveBoxes (restoreZero 0 F))
    (nn : ∀ μ, 0 ≤ restoreZero 0 F μ)
    (hm : 0 < M)
    (off : ∀ μ ∉ region M, act (full K k b) wide μ ≤ b^(3/2:ℝ) * wide μ)
    {W : ℝ} (hw : 0 ≤ W) (bound : ∀ μ, act (full K k b) wide μ ≤ W * wide μ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ, act (full K k b) wide μ ≤
      b^(3/2:ℝ) * wide μ + (r-b^(3/2:ℝ)) * A * restoreZero 0 F μ := by
  obtain ⟨d,hd,low⟩ := pos M hm
  let q := b^(3/2:ℝ)
  have rp : 0 < r-q := sub_pos.mpr hr
  let A := max 1 (W * M^(1/4:ℝ) / ((r-q)*d))
  have ha : 1 ≤ A := le_max_left _ _
  have ap := zero_lt_one.trans_le ha
  refine ⟨A,ha,fun μ => ?_⟩
  by_cases hμ : μ ∈ region M
  · have w : wide μ ≤ M^(1/4:ℝ) := Unified.Theory06.Vague.v_upper hμ.2
    have ba : W * M^(1/4:ℝ) ≤ A * ((r-q)*d) :=
      (div_le_iff₀ (mul_pos rp hd)).mp (le_max_right _ _)
    refine (bound μ).trans <| (mul_le_mul_of_nonneg_left w hw).trans ?_
    apply le_add_of_nonneg_of_le (mul_nonneg (Real.rpow_nonneg hb.1.le _) (wide_nn μ))
    apply ba.trans
    rw [← mul_assoc,mul_comm A (r-q)]
    exact mul_le_mul_of_nonneg_left (low μ hμ) (mul_nonneg rp.le ap.le)
  · exact (off μ hμ).trans <| le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg rp.le ap.le) (nn μ))

theorem geometric (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : b^(3/2:ℝ) < r)
    (lim : discreteLimit K (powerIndex α γ) b r (1/8) F)
    (pos : positiveBoxes (restoreZero 0 F))
    (hm : 0 < M) (off : ∀ μ ∉ region M,
      act (full K (powerIndex α γ) b) wide μ ≤ b^(3/2:ℝ) * wide μ) :
    let k := powerIndex α γ
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, ∀ μ,
      act (full K k (b^n)) wide μ ≤ A * r^n * wide μ := by
  let k := powerIndex α γ
  let q := b^(3/2:ℝ)
  have qp : 0 < q := Real.rpow_pos_of_pos hb.1 _
  have rp := qp.trans hr
  obtain ⟨W,hw,bound⟩ := short_wide actual hb
  obtain ⟨A,ha,step⟩ := affine hb hr pos (full_pos lim) hm off hw
    (fun μ => (bound b ⟨le_rfl,hb.2.le⟩ μ).2)
  have sem := ZoomAccess.scaleFromLaw actual (actual_scaling actual)
  have ini (ν) := ((actual_states actual).2.1 ν).1
  refine ⟨A,ha,fun n μ => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,action_one ini wide_m]
    exact le_mul_of_one_le_left (wide_nn μ) ha
  | succ n ih =>
    have i := wide_int actual _ (hpow hb n) μ
    have j := full_integrable lim (hpow hb n).1 μ
      (((actual_states actual).1 μ).heat _ (hpow hb n))
    obtain ⟨ix,eq⟩ := compose sem (wide_int actual) (hpow hb n) ⟨hb.1,hb.2.le⟩ μ
    have cmp : act (full K k (b^n)) (act (full K k b) wide) μ ≤
        ∫ ν, q * wide ν + (r-q)*A * restoreZero 0 F ν ∂full K k (b^n) μ :=
      integral_mono ix ((i.const_mul q).add (j.const_mul ((r-q)*A))) step
    have de := discrete_powers actual hb lim n μ
    unfold act at de ih
    rw [pow_succ,← eq]
    rw [integral_add (i.const_mul q) (j.const_mul ((r-q)*A)),integral_const_mul,
      integral_const_mul,de] at cmp
    refine cmp.trans ((add_le_add (mul_le_mul_of_nonneg_left ih qp.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dom_restored lim μ)
        (pow_nonneg rp.le n)) (mul_nonneg (sub_nonneg.mpr hr.le) (zero_le_one.trans ha)))).trans_eq ?_)
    rw [pow_succ]
    ring

theorem all_scales (actual : actualLaw.{v} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) (hρ : 0 ≤ ρ)
    {A : ℝ} (ha : 1 ≤ A)
    (geom : ∀ n : ℕ, ∀ μ, act (full K (powerIndex α γ) (b^n)) wide μ ≤
      A * (b^ρ)^n * wide μ) :
    let k := powerIndex α γ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus k s wide μ ≤ C * s^ρ * wide μ := by
  have sem := ZoomAccess.scaleFromLaw actual (actual_scaling actual)
  have bp := Real.rpow_pos_of_pos hb.1 ρ
  have ap := zero_lt_one.trans_le ha
  obtain ⟨W,hw,short⟩ := short_wide actual hb
  refine ⟨W*A/b^ρ,by positivity,fun s hs μ => ?_⟩
  obtain ⟨n,t,ht,rfl⟩ := split_ratio hb hs
  obtain ⟨ix,e⟩ := compose sem (wide_int actual) (hpow hb n)
    (show t ∈ Ioc (0:ℝ) 1 from ⟨hb.1.trans_le ht.1,ht.2⟩) μ
  rw [← full_read wide_m,← e]
  have i := wide_int actual _ (hpow hb n) μ
  have g := geom n μ
  unfold act at g
  refine (integral_mono ix (i.const_mul W) (fun ν => (short t ht ν).2)).trans ?_
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left g hw).trans
  have h : (b^ρ)^n * b^ρ ≤ (b^n*t)^ρ := by
    rw [Real.mul_rpow (pow_nonneg hb.1.le n) (hb.1.le.trans ht.1),
      ← Real.rpow_natCast_mul hb.1.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hb.1.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le ht.1 hρ) (pow_nonneg bp.le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ W*A/b^ρ)) (wide_nn μ))
  exact le_of_eq (by field_simp)

end SHEUnified.Group12.Ratio
end

#check SHEUnified.Group12.Ratio.actual_off
#print axioms SHEUnified.Group12.Ratio.actual_off
#check SHEUnified.Group12.Ratio.geometric
#print axioms SHEUnified.Group12.Ratio.geometric
#check SHEUnified.Group12.Ratio.all_scales
#print axioms SHEUnified.Group12.Ratio.all_scales
