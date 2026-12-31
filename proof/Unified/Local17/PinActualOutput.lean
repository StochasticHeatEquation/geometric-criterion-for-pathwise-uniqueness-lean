/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Output.lean. -/
import Unified.Local17.PinActualHeat
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Weighted
open scoped ENNReal NNReal Topology Unified.Conv
noncomputable section
namespace G17Closed.Actual

abbrev Output := Lp ℝ 2 unitBox
scoped instance : MeasurableSpace Output := borel Output
scoped instance : BorelSpace Output := ⟨rfl⟩
scoped instance : SecondCountableTopology Output := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

theorem output_norm (v : Output) : ‖v‖ₑ = l2 (fun z => ‖v z‖ₑ) := by
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (Lp.stronglyMeasurable v).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,l2]

theorem pull_linear (ν : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ)
    (hg : Measurable g) {C : ℝ≥0∞} (hc : C ≠ 0) (hc' : C ≠ ∞) (hmap : unitBox.map g ≤ C • ν)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hb : ∀ z, ‖w z‖ ≤ B) :
    ∃ L : Lp ℝ 2 ν →L[ℝ] Output,
      ∀ v, L v =ᵐ[unitBox] (fun z => w z * v (g z)) := by
  let f (v : Lp ℝ 2 ν) := fun z => w z * v (g z)
  have hm (v : Lp ℝ 2 ν) : Measurable (f v) :=
    hw.mul ((Lp.stronglyMeasurable v).measurable.comp hg)
  let K := ENNReal.ofReal B * C ^ (1/(2:ℝ≥0∞)).toReal
  have hk : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc')
  have he (v : Lp ℝ 2 ν) : eLpNorm (f v) 2 unitBox ≤ K * ‖v‖ₑ := by
    have h : ∀ᵐ z ∂unitBox, ‖f v z‖ ≤ B * ‖(v ∘ g) z‖ :=
      ae_of_all _ fun z => by rw [show f v z = _ from rfl,norm_mul]; exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
    apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm v).aestronglyMeasurable h 2).trans
    unfold K
    rw [← eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable hg.aemeasurable ,
      mul_assoc,Lp.eNorm_def]
    apply mul_le_mul_right
    exact (eLpNorm_mono_measure _ hmap).trans_eq (eLpNorm_smul_measure_of_ne_zero hc _ _ _)
  have hi (v : Lp ℝ 2 ν) : MemLp (f v) 2 unitBox :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((he v).trans_lt (ENNReal.mul_lt_top hk.lt_top eNorm_lt_top))
  have hp {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂ν, p z) : ∀ᵐ z ∂unitBox, p (g z) :=
    ae_of_ae_map hg.aemeasurable (ae_mono hmap (Measure.ae_smul_measure h _))
  let L : Lp ℝ 2 ν →ₗ[ℝ] Output := {
    toFun := fun v => (hi v).toLp _
    map_add' := by
      intro v u
      apply Lp.ext
      filter_upwards [(hi (v+u)).coeFn_toLp, Lp.coeFn_add ((hi v).toLp _) ((hi u).toLp _),
        (hi v).coeFn_toLp,(hi u).coeFn_toLp,hp (Lp.coeFn_add v u)] with z h h' a b c
      simp only [h,h',Pi.add_apply,a,b,f,c,mul_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [(hi (c • v)).coeFn_toLp,Lp.coeFn_smul c ((hi v).toLp _),(hi v).coeFn_toLp,
        hp (Lp.coeFn_smul c v)] with z h h' a b
      simp only [RingHom.id_apply,h,h',Pi.smul_apply,a,f,b,smul_eq_mul,mul_left_comm] }
  have hn (v) : ‖L v‖ ≤ K.toReal * ‖v‖ := by
    have hL : ‖L v‖ₑ = eLpNorm (f v) 2 unitBox := by
      rw [Lp.eNorm_def]
      exact eLpNorm_congr_ae (hi v).coeFn_toLp
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hk eNorm_ne_top) (hL.le.trans (he v))
    simpa [ENNReal.toReal_mul] using ht
  exact ⟨L.mkContinuous _ hn,fun v => (hi v).coeFn_toLp⟩

theorem output_cut (c : ℝ) :
    ∃ L : Output →L[ℝ] Output, ∀ v, L v =ᵐ[unitBox] (before c).indicator (fun z => v z) := by
  have hm : MeasurableSet (before c) := measurableSet_lt measurable_fst measurable_const
  obtain ⟨L,h⟩ := pull_linear unitBox id measurable_id (C:=1) one_ne_zero ENNReal.one_ne_top
    (by simp) (measurable_const (a:=(1:ℝ)) |>.indicator hm)
    (B:=1) (fun z => by by_cases hz : z ∈ before c <;> simp [hz])
  refine ⟨L,fun v => (h v).trans (ae_of_all _ fun z => ?_)⟩
  by_cases hz : z ∈ before c <;> simp [hz]

variable {r c : ℝ}

theorem pull_ae (hr : 0 < r) {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂boxMeasure r, p z) :
    ∀ᵐ z ∂unitBox, p (dilate r z) := by
  rw [← scale_volume hr] at h
  exact ae_of_ae_map (measurable_dilate r).aemeasurable
    (Measure.absolutelyContinuous_smul (by positivity : ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt r) ≠ 0) |>.ae_le h)

theorem box_le (r : ℝ) : boxMeasure r ≤ volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

def Reads (r k x c : ℝ) (L : Conv.Space →L[ℝ] Output) :=
  ∀ v, L v =ᵐ[unitBox] (before c).indicator (fun z => w x z * (v (dilate r z) / r^k))

theorem reader (hr : 0 < r) (hc : c < 1) (k x : ℝ) :
    ∃ L, Reads r k x c L := by
  let C := ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt r)
  have hC : C ≠ 0 := by unfold C; positivity
  have hC' : C ≠ ∞ := by unfold C; finiteness
  have hmap : unitBox.map (dilate r) ≤ C⁻¹ • volume := by
    apply le_trans _ (show C⁻¹ • boxMeasure r ≤ C⁻¹ • volume from fun s => mul_le_mul_right (box_le r s) C⁻¹)
    rw [← scale_volume hr,smul_smul,show C⁻¹ * _ = 1 from ENNReal.inv_mul_cancel hC hC',one_smul]
  have hm : MeasurableSet (before c) := measurableSet_lt measurable_fst measurable_const
  obtain ⟨B,hB,h⟩ := MildKernel.bounds (T:=c.toNNReal) (r:=1) (by simp [hc]) x
  let d := fun z => w x z / r^k
  have hbound (z) : ‖(Ioo (0:ℝ) c).indicator (fun _ => d z) z.1‖ ≤ B / r^k := by
    by_cases hz : z.1 ∈ Ioo (0:ℝ) c
    · rw [indicator_of_mem hz,norm_div,Real.norm_of_nonneg (Real.rpow_pos_of_pos hr _).le]
      exact div_le_div_of_nonneg_right (h _ ⟨hz.1.le,hz.2.le.trans (Real.le_coe_toNNReal _)⟩ z.2).1 (by positivity)
    rw [indicator_of_notMem hz,norm_zero]
    positivity
  have he (z) : (Ioo (0:ℝ) c).indicator (fun _ => d z) z.1 =
      (Prod.fst ⁻¹' Ioo (0:ℝ) c).indicator d z := by
    by_cases hz : z.1 ∈ Ioo (0:ℝ) c <;> simp [hz]
  simp_rw [he] at hbound
  obtain ⟨L,hL⟩ := pull_linear volume _ (measurable_dilate r) (ENNReal.inv_ne_zero.mpr hC')
    (ENNReal.inv_ne_top.mpr hC) hmap (((measurable_w x).div_const _).indicator
      (measurable_fst measurableSet_Ioo)) hbound
  refine ⟨L,fun v => ?_⟩
  have hp : ∀ᵐ z ∂unitBox, z.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hp,hL v] with z hz h'
  by_cases ht : z.1 < c <;> simp [h',before,hz.1,ht,div_mul_eq_mul_div,mul_div_assoc]
end G17Closed.Actual
