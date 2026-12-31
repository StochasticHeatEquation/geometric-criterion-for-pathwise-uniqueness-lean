import Unified.DotTakeover.Zoom18.OrdinaryImports
import Unified.Theory03.PowerShortInterval
import Group12Main.Core64
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Drift
universe v
variable {K : Law} {α γ s D k d : ℝ}

theorem actual_mean (actual : actualLaw.{v} K α γ)
    (hs : s ∈ Ioc (0:ℝ) 1) (hd : 0 < D) (μ : FM) :
    let k := powerIndex α γ
    Integrable (fun ν => Unified.Local17.Physical.moment ν D) (full K k s μ) ∧
    (∫ ν, Unified.Local17.Physical.moment ν D ∂full K k s μ) = s^(-k) * Unified.Local17.Physical.moment μ (1+(D-1)*s) := by
  let k := powerIndex α γ
  obtain ⟨_,unit,_⟩ := actual_states actual
  have h := mean_of_unit (actual_scaling actual) (fun μ => (unit μ).2.2)
    (fun μ => (unit μ).1) (1-s).toNNReal (mul_pos hs.1 hd) μ
  unfold meanAt at h
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),show 1-s+s*D = 1+(D-1)*s by ring] at h
  have mm := moment_meas hd
  dsimp only
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),
    integrable_map_measure mm.aestronglyMeasurable (focus_meas _ _ _).aemeasurable,
    integral_map (focus_meas _ _ _).aemeasurable mm.aestronglyMeasurable]
  simp only [Function.comp_def,focus_probe hs.1 hd,integral_const_mul,h.2]
  exact ⟨h.1.const_mul _,trivial⟩

theorem heat_dom {t : ℝ} (ht : t ∈ Icc (1:ℝ) D) (μ : FM) :
    Unified.Local17.Physical.moment μ t ≤ Real.sqrt D * Unified.Local17.Physical.moment μ D := by
  have tp := zero_lt_one.trans_le ht.1
  have dp := tp.trans_le ht.2
  unfold Unified.Local17.Physical.moment
  rw [← integral_const_mul]
  refine integral_mono (moment_int _ tp) ((moment_int _ dp).const_mul _) ?_
  intro z
  change heatKernel t z ≤ Real.sqrt D * heatKernel D z
  rw [heatKernel, ite_eq_left tp, heatKernel, ite_eq_left dp,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi) D, mul_inv_rev, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt D ≠ 0), one_mul]
  refine mul_le_mul (inv_anti₀ (by positivity : 0 < Real.sqrt (2*Real.pi))
    (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht.1)))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num))

theorem cost_mean (actual : actualLaw.{v} K α γ)
    (hs : s ∈ Ioc (0:ℝ) 1) (hd : 1 ≤ D) (μ : FM) :
    let k := powerIndex α γ
    (∫ ν, Unified.Local17.Physical.moment ν D ∂full K k s μ) ≤ (s^(-k)*Real.sqrt D) * Unified.Local17.Physical.moment μ D := by
  dsimp only
  rw [(actual_mean actual hs (zero_lt_one.trans_le hd) μ).2,mul_assoc]
  have ht : 1+(D-1)*s ∈ Icc (1:ℝ) D := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd) hs.1.le)
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr hd) hs.2]
  exact mul_le_mul_of_nonneg_left (heat_dom ht μ) (Real.rpow_nonneg hs.1.le _)

def occupied (R : ℝ) : Set FM :=
  {ν | 0 < ν.toMeasure (Icc (-R) R)}

lemma occ_meas (R : ℝ) : MeasurableSet (occupied R) :=
  Theory03.Forward.measurable_occupied measurableSet_Icc

lemma occ_pull (hs : 0 < s) (k x R : ℝ) :
    focus s k x ⁻¹' occupied R =
      {ν : FM | 0 < ν.toMeasure (Icc (x-Real.sqrt s*R) (x+Real.sqrt s*R))} := by
  have sp := Real.sqrt_pos.mpr hs
  have hp := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs (-k-1/2))
  have e : (fun z : ℝ => (z-x)/Real.sqrt s) ⁻¹' Icc (-R) R =
      Icc (x-Real.sqrt s*R) (x+Real.sqrt s*R) := by
    ext z
    simp only [mem_preimage,mem_Icc,le_div_iff₀ sp,div_le_iff₀ sp]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith
  ext ν
  change 0 < (ENNReal.ofReal (s^(-k-1/2)) • ν.toMeasure.map
    (fun z : ℝ => (z-x)/Real.sqrt s)) (Icc (-R) R) ↔ _
  rw [smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) measurableSet_Icc,e]
  exact ⟨fun h => pos_iff_ne_zero.mpr fun he => h.ne' (mul_eq_zero.mpr (Or.inr he)),
    fun h => pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' h.ne')⟩

/-- The translated width-four read is bounded by the input price, including
    non-atomic and singular starts. -/
lemma translated_heat (hs : s ∈ Ioc (0:ℝ) 1) (k x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM, Unified.Local17.Physical.moment (focus s k x μ) 4 ≤ C * Unified.Local17.Physical.moment μ 128 := by
  let A := (Real.sqrt (2*Real.pi*4))⁻¹
  let B := (Real.sqrt (2*Real.pi*128))⁻¹
  have sp := hs.1
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := by unfold B; positivity
  let L := A * Real.exp (x^2/8) / B
  have lp : 0 < L := by unfold L; positivity
  let f := fun z : ℝ => (z-x)/Real.sqrt s
  have cf : Continuous f := by unfold f; fun_prop
  have e (z : ℝ) : heatKernel 4 (f z) ≤ L * heatKernel 128 z := by
    have p : (z-x)^2 ≤ ((z-x)/Real.sqrt s)^2 := by
      rw [div_pow,Real.sq_sqrt sp.le]
      exact le_div_self (sq_nonneg _) sp hs.2
    have q : -(f z)^2/(2*4) ≤ x^2/8 + -z^2/(2*128) := by
      unfold f
      nlinarith [sq_nonneg (z-2*x),sq_nonneg z]
    rw [heatKernel, ite_eq_left (by norm_num : (0:ℝ) < 4),
      heatKernel,ite_eq_left (by norm_num : (0:ℝ)<128)]
    change A * _ ≤ L * (B * _)
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr q) ap.le).trans
    rw [Real.exp_add,← mul_assoc,← mul_assoc,show L*B = A * Real.exp (x^2/8)
      from div_mul_cancel₀ _ bp.ne']
  refine ⟨s^(-k-1/2) * L,by positivity,fun μ => ?_⟩
  change (∫ z, heatKernel 4 z ∂(ENNReal.ofReal (s^(-k-1/2)) • μ.toMeasure.map f)) ≤ _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map cf.measurable.aemeasurable
      (continuous_heatKernel (by norm_num : (0:ℝ)<4)).aestronglyMeasurable,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg sp.le _)
  unfold Unified.Local17.Physical.moment
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    ((moment_int _ (by norm_num : (0:ℝ)<128)).const_mul _) (ae_of_all _ e)

theorem physical_compact (actual : actualLaw.{v} K α γ)
    (hs : s ∈ Ioc (0:ℝ) 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (K s.toNNReal μ).real (occupied R) ≤ C * Unified.Local17.Physical.moment μ 128 := by
  classical
  let k := powerIndex α γ
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  obtain ⟨D,L,pd,pl,unit⟩ := Theory03.power_unit_survival actual
  obtain ⟨A,pa,hold⟩ := Local18.local_survival pd.le (by linarith : 0 < L) unit
  have sp := Real.sqrt_pos.mpr hs.1
  let J (x : ℝ) := Icc (x-Real.sqrt s*2) (x+Real.sqrt s*2)
  let E (x : ℝ) := {ν : FM | 0 < ν.toMeasure (J x)}
  choose C hc cmp using translated_heat hs k
  have bound (x : ℝ) (μ : FM) :
      (K s.toNNReal μ).real (E x) ≤ A*C x * Unified.Local17.Physical.moment μ 128 := by
    have h := hold (focus s k x μ)
    have sc := actual_scaling actual s s x hs.1 hs.1.le le_rfl μ
    rw [div_self hs.1.ne',Real.toNNReal_one] at sc
    change (K 1 (focus s k x μ)).real (occupied 2) ≤ _ at h
    rw [← sc,map_measureReal_apply (focus_meas _ _ _) (occ_meas _),occ_pull hs.1] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (cmp x μ) pa).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨T,_,fin,cov⟩ := (isCompact_Icc (a := -R) (b := R)).finite_cover_balls sp
  letI : Fintype T := fin.fintype
  refine ⟨∑ x : T, A*C x.val,Finset.sum_nonneg fun x _ => mul_nonneg pa (hc _),fun μ => ?_⟩
  have sub : occupied R ⊆ ⋃ x : T, E x.val := by
    intro ν hν
    have h : 0 < ν.toMeasure (⋃ x : T, J x.val) := by
      refine lt_of_lt_of_le hν (measure_mono ?_)
      intro y hy
      obtain ⟨x,hx,hb⟩ := mem_iUnion₂.mp (cov hy)
      refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
      exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
    exact mem_iUnion.mpr (exists_measure_pos_of_not_measure_iUnion_null h.ne')
  rw [Finset.sum_mul]
  exact (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun x _ => bound x.val μ))

theorem compact_output (actual : actualLaw.{v} K α γ)
    (hs : s ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (full K (powerIndex α γ) s μ).real (occupied R) ≤ C * Unified.Local17.Physical.moment μ 128 := by
  have ht : 1-s ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
  obtain ⟨C,p,h⟩ := physical_compact actual ht (Real.sqrt s*R)
  refine ⟨C,p,fun μ => ?_⟩
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),map_measureReal_apply
    (focus_meas _ _ _) (occ_meas _),occ_pull hs.1,zero_add,zero_sub]
  exact h μ

lemma exterior (hd : 0 < D) {δ : ℝ} (pd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ν : FM, ν ∉ occupied R →
      Unified.Local17.Physical.moment ν D ≤ δ * Unified.Local17.Physical.moment ν (2*D) := by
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
  unfold Unified.Local17.Physical.moment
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
    Real.exp_add,← mul_assoc,← mul_assoc]
  simpa only [A, B, mul_assoc] using (mul_le_mul_of_nonneg_right w (Real.exp_pos (-x^2/(2*(2*D)))).le)

end SHEUnified.Group12.Drift
end

#check SHEUnified.Group12.Drift.actual_mean
#print axioms SHEUnified.Group12.Drift.actual_mean
#check SHEUnified.Group12.Drift.heat_dom
#print axioms SHEUnified.Group12.Drift.heat_dom
#check SHEUnified.Group12.Drift.cost_mean
#print axioms SHEUnified.Group12.Drift.cost_mean
#check SHEUnified.Group12.Drift.occ_pull
#print axioms SHEUnified.Group12.Drift.occ_pull
#check SHEUnified.Group12.Drift.translated_heat
#print axioms SHEUnified.Group12.Drift.translated_heat
#check SHEUnified.Group12.Drift.physical_compact
#print axioms SHEUnified.Group12.Drift.physical_compact
#check SHEUnified.Group12.Drift.compact_output
#print axioms SHEUnified.Group12.Drift.compact_output
#check SHEUnified.Group12.Drift.exterior
#print axioms SHEUnified.Group12.Drift.exterior
