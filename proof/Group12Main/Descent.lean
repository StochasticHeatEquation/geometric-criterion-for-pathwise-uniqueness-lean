import Group12Main.Thermal
import Group12Main.Original
import Group12Main.Thresholds
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Drift
universe v
variable {K : Law} {α γ k b s D l m C : ℝ}

section Descent
open Unified.Local17.Bands
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {n : ℕ}
theorem physical64 (μ : State) (hz : 1 ≤ Z μ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hn : (64:ℝ) ≤ (n:ℝ)*(1-γ))
    (ad : Adapted F X) (mean : heatProjection P F X) (tr : devTransition P F X k γ C)
    (law : P.map (X (1-b).toNNReal) = K (1-b).toNNReal μ.val)
    (trace : heatTrace P F μ.val X 1 k 0 (1-b).toNNReal) :
    (1+Z μ)^64 * down K b μ.val ≤ 2^64 * (8*((n:ℝ)+1)*C)^n := by
  let T := (1-b).toNNReal
  have pt : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  have e : 1-(T:ℝ) = b := by
    rw [show (T:ℝ) = 1-b from Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_sub_cancel]
  have ht : (T:ℝ) < 1 := by linarith [hb.1]
  have eq : Bands.heatRead 1 k 1 0 μ.val = Z μ := by simp [Bands.heatRead,centered,Z]
  have h := heatDescent ad mean tr hc hg pt ht trace
    (eq.symm ▸ (zero_lt_one.trans_le hz) : 0 < Bands.heatRead 1 k 1 0 μ.val) n
  dsimp only at h
  rw [eq,e] at h
  simp only [Bands.heatRead,Real.one_rpow,one_mul,centered] at h
  rw [down,← law,map_measureReal_apply ad.measurable
    (measurableSet_le (moment_meas hb.1) measurable_const)]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)).trans (bands64 hz hc hg hn)

theorem actual64 (actual : actualLaw.{v} K α γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : State, 1 ≤ Z μ →
      (1+Z μ)^64 * down K b μ.val ≤ A := by
  obtain ⟨C,hc,dev⟩ := actual_deviation actual
  have hg : 0 ≤ γ ∧ γ < 1 := by
    rcases actual with ⟨hg,_⟩ | ⟨a,hg,_⟩
    · exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hg.1,hg.2⟩
    · exact ⟨(one_div_nonneg.mpr (zero_le_one.trans a.property.1.le)).trans hg.1,hg.2⟩
  obtain ⟨n,h⟩ := exists_nat_ge (64/(1-γ))
  have hn := (div_le_iff₀ (by linarith [hg.2] : 0 < 1-γ)).mp h
  refine ⟨2^64 * (8*((n:ℝ)+1)*C)^n,by positivity,?_⟩
  intro b hb μ hz
  rcases actual with ⟨h,rfl,rfl,ex⟩ | ⟨a,h,rfl,rfl,ex⟩
  · obtain ⟨Ω,m,P,pr,F,ir,ic,W,X,u,sol⟩ := ex μ.val μ.property
    exact physical64 μ hz hb hc hg.1 hn sol.paths.adapted (Original.white_heat sol.weakSolution).projection
      (fun d => ⟨_,inferInstance,Shift.white_transition sol d,dev d⟩)
      (Shift.white_from_state (Shift.white_start_iff.mp sol).2 _)
      (white_trace sol hb (powerIndex 2 γ))
  · obtain ⟨Ω,m,P,pr,F,ir,ic,D,X,u,sol⟩ := ex μ.val μ.property
    exact physical64 μ hz hb hc hg.1 hn sol.paths.adapted (Original.marked_heat sol.weakSolution).projection
      (fun d => ⟨_,inferInstance,Shift.jump_transition sol d,dev d⟩)
      (Shift.jump_from_state (Shift.jump_start_iff.mp sol).2 _)
      (jump_trace sol hb (powerIndex a.val γ))

end Descent

theorem drop64 (actual : actualLaw.{v} K α γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ : FM, 1 ≤ moment μ 1 →
      (1+moment μ 1)^64 * (full K (powerIndex α γ) s μ).real
        (narrowTail (s^(-powerIndex α γ)*moment μ 1)) ≤ C := by
  obtain ⟨C,hc,bad⟩ := actual64 actual
  refine ⟨C,hc,fun s hs μ hz => ?_⟩
  have ne : μ ≠ 0 := by
    intro h
    rw [h,Unified.Local17.Physical.moment_zero] at hz
    linarith
  let k := powerIndex α γ
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  have sub : (full K k s μ).real (narrowTail (s^(-k)*moment μ 1)) ≤ down K s μ := by
    rw [full,Kernel.map_apply _ (focus_meas _ _ _),map_measureReal_apply
      (focus_meas _ _ _) (tail_meas _)]
    refine measureReal_mono ?_ (measure_ne_top (K (1-s).toNNReal μ) _)
    intro ξ h
    change moment (focus s k 0 ξ) 1 ≤ s^(-k)*moment μ 1/2 at h
    rw [focus_narrow hs.1,mul_div_assoc] at h
    exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hs.1 _)
  apply (mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ (1+moment μ 1)^64)).trans
  rcases hs.2.eq_or_lt with e|lt
  · subst s
    have notin : μ ∉ {ν : FM | moment ν 1 ≤ moment μ 1/2} := by
      change ¬ moment μ 1 ≤ moment μ 1/2
      linarith
    rw [down,sub_self,Real.toNNReal_zero,((actual_states actual).1 μ).zero,Measure.real,
      Measure.dirac_apply' _ (measurableSet_le (moment_meas zero_lt_one) measurable_const),
      indicator_of_notMem notin,ENNReal.toReal_zero,mul_zero]
    exact hc
  exact bad s ⟨hs.1,lt⟩ ⟨μ,ne⟩ hz

theorem probQ (actual : actualLaw.{v} K α γ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    IsProbabilityMeasure (full K (powerIndex α γ) s μ) :=
  ⟨full_mass _ μ (((actual_states actual).1 μ).heat s hs)⟩

def W (D l m : ℝ) (ν : FM) := weight l m (moment ν D) (moment ν 1)

theorem intW (actual : actualLaw.{v} K α γ) (hd : 0 < D)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : 0 ≤ m)
    (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    Integrable (W D l m) (full K (powerIndex α γ) s μ) := by
  letI := probQ actual hs μ
  have mw : Measurable (W D l m) := by
    have z := moment_meas zero_lt_one
    have y := moment_meas hd
    unfold W weight
    fun_prop
  have h := (actual_mean actual hs hd μ).1
  refine ((integrable_const (1:ℝ)).add h).mono_nonneg mw.aestronglyMeasurable
    (ae_of_all _ fun ν => weight_nn (tail_nonneg ν D) (tail_nonneg ν 1) l m) ?_
  exact ae_of_all _ fun ν => bare (tail_nonneg ν D) (tail_nonneg ν 1) hl hm

theorem zeroW (actual : actualLaw.{v} K α γ) (hl : l ∈ Icc (1/8:ℝ) (3/4))
    (s D m : ℝ) (hd : 0 < D) :
    act (full K (powerIndex α γ) s) (W D l m) 0 = 0 ∧ W D l m 0 = 0 := by
  have lp : l ≠ 0 := by linarith [hl.1]
  have z : W D l m 0 = 0 := by simp [W,weight,Real.zero_rpow lp]
  refine ⟨?_,z⟩
  have mw : Measurable (W D l m) := by
    have zz := moment_meas zero_lt_one
    have yy := moment_meas hd
    unfold W weight
    fun_prop
  rw [act,full,Kernel.map_apply _ (focus_meas _ _ _),(actual_states actual).2.2,
    Measure.map_dirac' (focus_meas _ _ _),focus_zero,integral_dirac' _ _ mw.stronglyMeasurable,z]

theorem large_read (actual : actualLaw.{v} K α γ) (hd : 1 ≤ D)
    (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) (hz : 1 ≤ moment μ 1)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12)
    (tail : (1+moment μ 1)^64 * (full K (powerIndex α γ) s μ).real
      (narrowTail (s^(-powerIndex α γ)*moment μ 1)) ≤ C) :
    let k := powerIndex α γ
    let S := s^(-k)
    act (full K k s) (W D l m) μ ≤
      (coeff S * (1+S*Real.sqrt D) + ((1+S*Real.sqrt D)+C)/(1+moment μ 1)) * W D l m μ := by
  letI := probQ actual hs μ
  have pd := zero_lt_one.trans_le hd
  have ne : μ ≠ 0 := by
    intro h
    rw [h,Unified.Local17.Physical.moment_zero] at hz
    linarith
  exact mean_large (Y := fun ν : FM => moment ν D) (Z := fun ν : FM => moment ν 1)
    (actual_mean actual hs pd μ).1 (fun ν => tail_nonneg ν _)
    (fun ν => tail_nonneg ν _) (moment_pos ⟨μ,ne⟩ pd) hz (Real.rpow_pos_of_pos hs.1 _)
    hl hm (intW actual pd hl (by linarith [hm.1]) hs μ)
    (cost_mean actual hs hd μ) (tail_meas _) tail

theorem short_all (actual : actualLaw.{v} K α γ) (hd : 1 ≤ D)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      ∀ s ∈ Icc b 1, ∀ μ, act (full K (powerIndex α γ) s) (W D l m) μ ≤ T * W D l m μ := by
  let k := powerIndex α γ
  let T := b^(-k)
  let B := T*Real.sqrt D
  have tp : 0 < T := Real.rpow_pos_of_pos hb.1 _
  have bp : 0 ≤ B := mul_nonneg tp.le (Real.sqrt_nonneg D)
  have pd := zero_lt_one.trans_le hd
  have kp : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 1/2).trans (power_half actual)
  obtain ⟨C,hc,tail⟩ := drop64 actual
  let c₁ := (4:ℝ)^12 * (1+B) + ((1+B)+C)
  let c₂ := 1 * (2+2*B) * (1+1)^12
  refine ⟨max c₁ c₂,le_trans (by unfold c₁; positivity) (le_max_left _ _),?_⟩
  intro l hl m hm s hs μ
  have h : s ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le hs.1,hs.2⟩
  have u : s^(-k) ≤ T := Real.rpow_le_rpow_of_nonpos hb.1 hs.1 (neg_nonpos.mpr kp)
  have v : 1 ≤ s^(-k) := by
    simpa using Real.rpow_le_rpow_of_nonpos h.1 h.2 (neg_nonpos.mpr kp)
  have nn : 0 ≤ W D l m μ := weight_nn (tail_nonneg μ D) (tail_nonneg μ 1) _ _
  by_cases big : 1 ≤ moment μ 1
  · have q := large_read actual hd h μ big hl hm (tail s h μ big)
    exact q.trans (mul_le_mul_of_nonneg_right
      ((short_constant v u hc (Real.sqrt_nonneg D) (tail_nonneg μ 1)).trans (le_max_left c₁ c₂)) nn)
  by_cases z : μ = 0
  · subst μ
    exact (zeroW actual hl s D m pd).1.le.trans
      (mul_nonneg ((by unfold c₁; positivity : 0 ≤ c₁).trans (le_max_left _ _)) nn)
  letI := probQ actual h μ
  have ey : (∫ ν, moment ν D ∂full K k s μ) ≤ B * moment μ D :=
    (cost_mean actual h hd μ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg D)) (tail_nonneg μ D))
  have iy := (actual_mean actual h pd μ).1
  have pos := moment_pos ⟨μ,z⟩ pd
  have price := mean_low (A := (univ : Set FM)) (Y := fun ν => moment ν D)
    (U := fun ν => moment ν D) (Z := fun ν => moment ν 1)
    iy iy (fun ν => tail_nonneg ν D) (fun ν => tail_nonneg ν D)
    (fun ν => tail_nonneg ν 1) pos (tail_nonneg μ 1) (lt_of_not_ge big).le
    zero_lt_one le_rfl hl hm (intW actual pd hl (by linarith [hm.1]) h μ)
    bp ey ey MeasurableSet.univ (.inr ⟨by simp,fun _ h => (h (mem_univ _)).elim⟩)
  exact price.trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) nn)

end SHEUnified.Group12.Drift
end

#check SHEUnified.Group12.Drift.physical64
#print axioms SHEUnified.Group12.Drift.physical64
#check SHEUnified.Group12.Drift.actual64
#print axioms SHEUnified.Group12.Drift.actual64
#check SHEUnified.Group12.Drift.drop64
#print axioms SHEUnified.Group12.Drift.drop64
#check SHEUnified.Group12.Drift.probQ
#print axioms SHEUnified.Group12.Drift.probQ
#check SHEUnified.Group12.Drift.intW
#print axioms SHEUnified.Group12.Drift.intW
#check SHEUnified.Group12.Drift.zeroW
#print axioms SHEUnified.Group12.Drift.zeroW
#check SHEUnified.Group12.Drift.large_read
#print axioms SHEUnified.Group12.Drift.large_read
#check SHEUnified.Group12.Drift.short_all
#print axioms SHEUnified.Group12.Drift.short_all
