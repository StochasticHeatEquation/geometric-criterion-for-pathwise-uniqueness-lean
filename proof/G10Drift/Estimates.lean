import G10Drift.Bands
import G10Drift.Tail

/-! Local integration test, using the proofs of Group12Main.Thermal,
Descent and ActualWide with the stochastic interfaces isolated. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12.Drift
namespace SHEUnified.Group10Drift
variable {K : Law} {k b s D l m C : ℝ}


lemma exterior (hd : 0 < D) {δ : ℝ} (pd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ν : FM, ν ∉ occupied R →
      moment ν D ≤ δ * moment ν (2*D) := by
  let A := (Real.sqrt (2*Real.pi*D))⁻¹
  let B := (Real.sqrt (2*Real.pi*(2*D)))⁻¹
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  let R := 1 + 4*D*(A/(δ*B))
  have r : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  refine ⟨R,zero_lt_one.trans_le r,fun ν hν => ?_⟩
  have z : ν.toMeasure (Icc (-R) R) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hν)
  have ae : ∀ᵐ x ∂ν.toMeasure, x ∉ Icc (-R) R := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using z
  unfold moment
  rw [← integral_const_mul]
  apply integral_mono_ae (moment_int _ hd) ((moment_int _ (by positivity : 0 < 2*D)).const_mul _)
  filter_upwards [ae] with x hx
  have xx : R ≤ x^2 := by
    have a : R < |x| := lt_of_not_ge fun q => hx (abs_le.mp q)
    nlinarith [sq_abs x]
  have q : A/(δ*B) ≤ Real.exp (x^2/(4*D)) := by
    refine le_trans ((le_div_iff₀ (by positivity : 0 < 4*D)).mpr ?_)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    unfold R at xx
    linarith
  have w : A * Real.exp (-(x^2/(4*D))) ≤ δ*B := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (δ*B)]
    exact (div_le_iff₀ (by positivity)).mp q
  rw [heatKernel,ite_eq_left hd,heatKernel,ite_eq_left (by positivity : 0 < 2*D),
    show -x^2/(2*D) = -(x^2/(4*D))+ -x^2/(2*(2*D)) by ring,
    Real.exp_add,← mul_assoc,← mul_assoc δ]
  exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le

theorem drop64 (hK : KernelData K k) (source : Physical64 K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ : FM, 1 ≤ moment μ 1 →
      (1+moment μ 1)^64 * (full K k s μ).real
        (narrowTail (s^(-k)*moment μ 1)) ≤ C := by
  obtain ⟨C,hc,bad⟩ := source
  refine ⟨C,hc,fun s hs μ hz => ?_⟩
  have ne : μ ≠ 0 := by
    intro h
    rw [h,moment_zero] at hz
    linarith
  have : ∀ t, IsMarkovKernel (K t) := hK.markov
  have sub : (full K k s μ).real (narrowTail (s^(-k)*moment μ 1)) ≤ lowerEvent K s μ := by
    rw [full,Kernel.map_apply _ (focus_meas _ _ _),map_measureReal_apply
      (focus_meas _ _ _) (tail_meas _)]
    refine measureReal_mono ?_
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
    rw [lowerEvent,sub_self,Real.toNNReal_zero,hK.initial μ,Measure.real,
      Measure.dirac_apply' _ (measurableSet_le (moment_meas zero_lt_one) measurable_const),
      indicator_of_notMem notin,ENNReal.toReal_zero,mul_zero]
    exact hc
  exact bad s ⟨hs.1,lt⟩ ⟨μ,ne⟩ hz

def W (D l m : ℝ) (ν : FM) := SHEUnified.Group12.Drift.weight l m (moment ν D) (moment ν 1)

theorem intW (hK : KernelData K k) (hd : 0 < D)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : 0 ≤ m)
    (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    Integrable (W D l m) (full K k s μ) := by
  have := probQ hK hs μ
  have mw : Measurable (W D l m) := by
    have z := moment_meas zero_lt_one
    have y := moment_meas hd
    unfold W SHEUnified.Group12.Drift.weight
    fun_prop
  have h := (zoom_mean hK hs hd μ).1
  refine ((integrable_const (1:ℝ)).add h).mono_nonneg mw.aestronglyMeasurable
    (ae_of_all _ fun ν => weight_nn (tail_nonneg ν D) (tail_nonneg ν 1) l m) ?_
  exact ae_of_all _ fun ν => bare (tail_nonneg ν D) (tail_nonneg ν 1) hl hm

theorem zeroW (hK : KernelData K k) (hl : l ∈ Icc (1/8:ℝ) (3/4))
    (s D m : ℝ) (hd : 0 < D) :
    act (full K k s) (W D l m) 0 = 0 ∧ W D l m 0 = 0 := by
  have lp : l ≠ 0 := by linarith [hl.1]
  have z : W D l m 0 = 0 := by simp [W,SHEUnified.Group12.Drift.weight,Real.zero_rpow lp]
  refine ⟨?_,z⟩
  have mw : Measurable (W D l m) := by
    have zz := moment_meas zero_lt_one
    have yy := moment_meas hd
    unfold W SHEUnified.Group12.Drift.weight
    fun_prop
  rw [act,full,Kernel.map_apply _ (focus_meas _ _ _),hK.absorb,
    Measure.map_dirac' (focus_meas _ _ _),focus_zero,integral_dirac' _ _ mw.stronglyMeasurable,z]

theorem large_read (hK : KernelData K k) (hd : 1 ≤ D)
    (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) (hz : 1 ≤ moment μ 1)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12)
    (tail : (1+moment μ 1)^64 * (full K k s μ).real
      (narrowTail (s^(-k)*moment μ 1)) ≤ C) :
    let S := s^(-k)
    act (full K k s) (W D l m) μ ≤
      (coeff S * (1+S*Real.sqrt D) + ((1+S*Real.sqrt D)+C)/(1+moment μ 1)) * W D l m μ := by
  have := probQ hK hs μ
  have pd := zero_lt_one.trans_le hd
  have ne : μ ≠ 0 := by
    intro h
    rw [h,moment_zero] at hz
    linarith
  exact mean_large (Y := fun ν : FM => moment ν D) (Z := fun ν : FM => moment ν 1)
    (zoom_mean hK hs pd μ).1 (fun ν => tail_nonneg ν _)
    (fun ν => tail_nonneg ν _) (moment_pos ⟨μ,ne⟩ pd) hz (Real.rpow_pos_of_pos hs.1 _)
    hl hm (intW hK pd hl (by linarith [hm.1]) hs μ)
    (cost_mean hK hs hd μ) (tail_meas _) tail

theorem short_all (hK : KernelData K k) (source : Physical64 K) (hd : 1 ≤ D)
    (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      ∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (W D l m) μ ≤ T * W D l m μ := by
  let T := b^(-k)
  let B := T*Real.sqrt D
  have tp : 0 < T := Real.rpow_pos_of_pos hb.1 _
  have bp : 0 ≤ B := mul_nonneg tp.le (Real.sqrt_nonneg D)
  have pd := zero_lt_one.trans_le hd
  have kp : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 1/2).trans hK.half
  obtain ⟨C,hc,tail⟩ := drop64 hK source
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
  · have q := large_read hK hd h μ big hl hm (tail s h μ big)
    exact q.trans (mul_le_mul_of_nonneg_right
      ((short_constant v u hc (Real.sqrt_nonneg D) (tail_nonneg μ 1)).trans (le_max_left c₁ c₂)) nn)
  by_cases z : μ = 0
  · subst μ
    exact (zeroW hK hl s D m pd).1.le.trans
      (mul_nonneg ((by unfold c₁; positivity : 0 ≤ c₁).trans (le_max_left _ _)) nn)
  have := probQ hK h μ
  have ey : (∫ ν, moment ν D ∂full K k s μ) ≤ B * moment μ D :=
    (cost_mean hK h hd μ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg D)) (tail_nonneg μ D))
  have iy := (zoom_mean hK h pd μ).1
  have pos := moment_pos ⟨μ,z⟩ pd
  have price := mean_low (A := (univ : Set FM)) (Y := fun ν => moment ν D)
    (U := fun ν => moment ν D) (Z := fun ν => moment ν 1)
    iy iy (fun ν => tail_nonneg ν D) (fun ν => tail_nonneg ν D)
    (fun ν => tail_nonneg ν 1) pos (tail_nonneg μ 1) (lt_of_not_ge big).le
    zero_lt_one le_rfl hl hm (intW hK pd hl (by linarith [hm.1]) h μ)
    bp ey ey MeasurableSet.univ (.inr ⟨by simp,fun _ h => (h (mem_univ _)).elim⟩)
  exact price.trans (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) nn)

theorem bounded_region (hK : KernelData K k) (unit : UnitBound K) (hd : 128 ≤ D)
    (hs : s ∈ Ioo (0:ℝ) 1)
    (h₁ : 1+(D-1)*s ∈ Icc (1:ℝ) 64) (h₂ : 1+(2*D-1)*s ∈ Icc (1:ℝ) D)
    {R : ℝ} (hr : 1 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ region M, moment μ 1 ≤ R →
      ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      act (full K k s) (W D l m) μ ≤ s^(3/2:ℝ) * W D l m μ := by
  let S := s^(-k)
  let T := Real.sqrt D
  let B := S*T
  have hp := hs.1
  have dp : 0 < D := by linarith
  have sp : 0 < S := Real.rpow_pos_of_pos hp _
  have tp : 0 < T := Real.sqrt_pos.mpr dp
  have bp : 0 ≤ B := (mul_pos sp tp).le
  have uc : s ∈ Ioc (0:ℝ) 1 := ⟨hp,hs.2.le⟩
  obtain ⟨a,pa,ua,pay⟩ := choose_a (Real.rpow_pos_of_pos hp (3/2:ℝ)) bp hr
  obtain ⟨L,_,ext⟩ := exterior dp (by positivity : 0 < a^9)
  obtain ⟨J,pj,occ⟩ := compact_output hK unit hs L
  let τ := a^4/(J+1)
  let δ := a^9/(2*S*T)
  have pt : 0 < τ := by unfold τ; positivity
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨c,pc,mix⟩ := moment_margin pd
    (show 1+(D-1)*s ∈ Ioc (0:ℝ) 64 from ⟨zero_lt_one.trans_le h₁.1,h₁.2⟩)
  obtain ⟨M,pm,out⟩ := ratio_box pt (zero_lt_one.trans_le hr) (div_pos pd pc)
  refine ⟨M,pm,?_⟩
  intro μ outside hz l hl m hm
  by_cases z : μ = 0
  · subst μ
    rw [(zeroW hK hl s D m dp).1,(zeroW hK hl s D m dp).2,mul_zero]
  let x : State := ⟨μ,z⟩
  let Q := full K k s μ
  let : IsProbabilityMeasure Q := probQ hK uc μ
  have iy := (zoom_mean hK uc dp μ).1
  have iu := (zoom_mean hK uc (show 0 < 2*D by positivity) μ).1
  have yu : (∫ ν, moment ν (2*D) ∂Q) ≤ B * moment μ D := by
    rw [(zoom_mean hK uc (show 0 < 2*D by positivity) μ).2]
    exact (mul_le_mul_of_nonneg_left (heat_dom h₂ μ) sp.le).trans_eq (mul_assoc _ _ _).symm
  have small : (∫ ν, moment ν D ∂Q) ≤ a^9 * moment μ D ∨
      (Q.real (occupied L) ≤ a^4 ∧ ∀ ν ∉ occupied L, moment ν D ≤ a^9 * moment ν (2*D)) := by
    rcases le_total (Y x) τ with ht|ht
    · right
      refine ⟨(occ μ).trans ?_,ext⟩
      have t : (J+1)*Y x ≤ a^4 := (le_div_iff₀' (by positivity : 0 < J+1)).mp ht
      exact (mul_le_mul_of_nonneg_right (by linarith : J ≤ J+1) (yp x).le).trans t
    left
    have skip : x ∉ box Y Z M := fun h => outside ⟨h.2,h.1⟩
    rw [(zoom_mean hK uc dp μ).2]
    exact budget pa sp tp pc
      (heat_dom (show (128:ℝ) ∈ Icc (1:ℝ) D from ⟨by norm_num,hd⟩) μ)
      (out x skip ht hz) (mix x)
  have priced := mean_low (A := occupied L) (Y := fun ν => moment ν D)
    (U := fun ν => moment ν (2*D)) (Z := fun ν => moment ν 1)
    iy iu (fun ν => tail_nonneg ν D) (fun ν => tail_nonneg ν (2*D))
    (fun ν => tail_nonneg ν 1) (moment_pos x dp) (tail_nonneg μ 1) hz pa ua hl hm
    (intW hK dp hl (by linarith [hm.1]) uc μ) bp (cost_mean (D := D) hK uc (by linarith) μ)
    yu (occ_meas L) small
  exact priced.trans (mul_le_mul_of_nonneg_right pay
    (weight_nn (tail_nonneg μ D) (tail_nonneg μ 1) l m))

/-- The cost on a box is additive even if its Y_D coordinate is unbounded. -/
theorem box_cost (hK : KernelData K k) (hd : 128 ≤ D)
    (hs : s ∈ Ioo (0:ℝ) 1) (h₁ : 1+(D-1)*s ∈ Icc (1:ℝ) 64)
    {M : ℝ} {μ : FM} (inbox : μ ∈ region M)
    (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 12) :
    act (full K k s) (W D l m) μ ≤
      1 + s^(-k) * (Real.sqrt 128 * M) := by
  have uc : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have := probQ hK uc μ
  have dp : 0 < D := by linarith
  obtain ⟨iy,e⟩ := zoom_mean hK uc dp μ
  have hn : 0 ≤ m := by linarith [hm.1]
  apply mean_base (Y := fun ν => moment ν D) (Z := fun ν => moment ν 1)
    iy (fun ν => tail_nonneg ν D) (fun ν => tail_nonneg ν 1) hl hn (intW hK dp hl hn uc μ)
  rw [e]
  exact mul_le_mul_of_nonneg_left
    ((wide_time (show 1+(D-1)*s ∈ Icc (1:ℝ) 128 from ⟨h₁.1,by linarith [h₁.2]⟩) μ).trans
      (mul_le_mul_of_nonneg_left inbox.2 (Real.sqrt_nonneg _))) (Real.rpow_nonneg hs.1.le _)

end SHEUnified.Group10Drift
end

#check SHEUnified.Group10Drift.exterior
#print axioms SHEUnified.Group10Drift.exterior
#check SHEUnified.Group10Drift.drop64
#print axioms SHEUnified.Group10Drift.drop64
#check SHEUnified.Group10Drift.W
#print axioms SHEUnified.Group10Drift.W
#check SHEUnified.Group10Drift.intW
#print axioms SHEUnified.Group10Drift.intW
#check SHEUnified.Group10Drift.zeroW
#print axioms SHEUnified.Group10Drift.zeroW
#check SHEUnified.Group10Drift.large_read
#print axioms SHEUnified.Group10Drift.large_read
#check SHEUnified.Group10Drift.short_all
#print axioms SHEUnified.Group10Drift.short_all
#check SHEUnified.Group10Drift.bounded_region
#print axioms SHEUnified.Group10Drift.bounded_region
#check SHEUnified.Group10Drift.box_cost
#print axioms SHEUnified.Group10Drift.box_cost
