import Unified.Local16.StrongKernel
import PathCanonical22

/- Strict-past reconstruction and a separating measurable cost on Cad.
Absolute continuity is tested by equality of the mass of the RN part
with the left mass. A singular path cannot masquerade as the zero path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Scan_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open SHEUnified.Group22.PathReader (samples samples_limit samples_measurable fromPath
  fromPath_measurable reader_rn reader_density time)
open ClockRoot
attribute [local irreducible] fromPath

def scan (x : Cad) (z : ℝ × ℝ) : ℝ :=
  fromPath z.1.toNNReal x.val z.2

theorem scan_meas : Measurable (Function.uncurry scan) := by
  have ht : Measurable (fun p : Cad × ℝ × ℝ => p.2.1.toNNReal) :=
    measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd)
  have hx : Measurable (fun p : Cad × ℝ × ℝ => p.1.val) :=
    measurable_subtypeVal.comp measurable_fst
  have hz : Measurable (fun p : Cad × ℝ × ℝ => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hm : Measurable (fun p : Cad × ℝ × ℝ =>
      ((p.2.1.toNNReal,p.1.val),p.2.2)) := (ht.prodMk hx).prodMk hz
  have hn : Measurable (fun p : Cad × ℝ × ℝ => fromPath p.2.1.toNNReal p.1.val p.2.2) :=
    fromPath_measurable.comp hm
  change Measurable (fun p : Cad × ℝ × ℝ => (fromPath p.2.1.toNNReal p.1.val p.2.2 : ℝ))
  exact NNReal.continuous_coe.measurable.comp hn

def leftMass (x : Cad) (t : ℝ) : ℝ≥0 :=
  if 0 < t then (Function.leftLim x.val t.toNNReal).mass else 0

theorem leftMass_meas : Measurable (Function.uncurry leftMass) := by
  let u (p : Cad × ℝ) := samples p.2.toNNReal p.1.val
  have hu : Measurable u := samples_measurable
    (w:=fun p : Cad × ℝ => p.1.val) (measurable_real_toNNReal.comp measurable_snd)
    (fun q => Measurable.ite (measurableSet_lt measurable_const
      (measurable_real_toNNReal.comp measurable_snd))
      ((measurable_pi_apply q).comp (measurable_subtypeVal.comp measurable_fst)) measurable_const)
  apply measurable_of_tendsto_metrizable (f:=fun n p => (u p n).mass)
    (fun n => FiniteMeasure.continuous_mass.measurable.comp ((measurable_pi_apply n).comp hu))
  refine tendsto_pi_nhds.mpr ?_
  rintro ⟨x,t⟩
  by_cases ht : 0 < t
  · simp only [Function.uncurry,leftMass,ht,if_true]
    exact (FiniteMeasure.continuous_mass.tendsto _).comp
      (samples_limit (Real.toNNReal_pos.mpr ht) x.property)
  · simp [u,samples,Real.toNNReal_of_nonpos (le_of_not_gt ht),leftMass,ht,Function.uncurry,
      tendsto_const_nhds]

def Valid (x : Cad) : Prop :=
  ∀ᵐ t ∂time, (Function.leftLim x.val t.toNNReal).toMeasure =
    Paths.densityMeasure (fromPath t.toNNReal x.val)

theorem valid_meas : MeasurableSet {x | Valid x} := by
  let M (z : Cad × ℝ) := (leftMass z.1 z.2 : ℝ≥0∞)
  let Q (z : Cad × ℝ) := ∫⁻ y, (fromPath z.2.toNNReal z.1.val y : ℝ≥0∞)
  have hm : Measurable M := leftMass_meas.coe_nnreal_ennreal
  have hq : Measurable Q := by
    have h : Measurable (fun z : (Cad × ℝ) × ℝ =>
        ((z.1.2.toNNReal,z.1.1.val),z.2)) :=
      ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd
    exact (fromPath_measurable.comp h).coe_nnreal_ennreal.lintegral_prod_right'
  have hh := measurable_measure_prodMk_left (ν:=time) (measurableSet_eq_fun hm hq).compl
  suffices he : {x | Valid x} = {x | time (Prod.mk x ⁻¹' {z | M z = Q z}ᶜ) = 0} by
    rw [he]
    exact hh (measurableSet_singleton 0)
  ext x
  change Valid x ↔ time {t | ¬ M (x,t) = Q (x,t)} = 0
  rw [← ae_iff (p:=fun t => M (x,t) = Q (x,t))]
  apply eventually_congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  let μ := (Function.leftLim x.val t.toNNReal).toMeasure
  let ν := Paths.densityMeasure (fromPath t.toNNReal x.val)
  have hl : ν ≤ μ := by
    unfold ν Paths.densityMeasure fromPath
    exact (withDensity_congr_ae
      (reader_rn (samples_limit (Real.toNNReal_pos.mpr ht) x.property))).le.trans
        (Measure.withDensity_rnDeriv_le μ volume)
  haveI : IsFiniteMeasure ν := ⟨(hl univ).trans_lt (measure_lt_top μ univ)⟩
  have he : M (x,t) = μ univ := by
    simp only [M,leftMass,show 0 < t from ht,if_true,FiniteMeasure.ennreal_mass,μ]
  have he' : Q (x,t) = ν univ := by
    simp only [ν,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,Q]
  rw [he,he']
  exact ⟨fun h => congrArg (fun m : Measure ℝ => m univ) h,
    fun h => (Measure.eq_of_le_of_measure_univ_eq hl h.symm).symm⟩

open Classical in
def readCost (T : ℝ≥0) (x y : Cad) : ℝ≥0∞ :=
  if Valid x ∧ Valid y then eLpNorm (scan x - scan y) 2 (Clock.spaceTime T) else ∞

theorem readCost_meas (T : ℝ≥0) : Measurable (Function.uncurry (readCost T)) := by
  classical
  let D (p : Cad × Cad) := scan p.1 - scan p.2
  have m1 : Measurable (fun p : (Cad × Cad) × (ℝ × ℝ) => (p.1.1,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable (fun p : (Cad × Cad) × (ℝ × ℝ) => (p.1.2,p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable (fun p : (Cad × Cad) × (ℝ × ℝ) => scan p.1.1 p.2) :=
    scan_meas.comp m1
  have h2 : Measurable (fun p : (Cad × Cad) × (ℝ × ℝ) => scan p.1.2 p.2) :=
    scan_meas.comp m2
  have h : Measurable (Function.uncurry D) := h1.sub h2
  have he (p : Cad × Cad) : eLpNorm (D p) 2 (Clock.spaceTime T) =
      (∫⁻ z, ‖D p z‖ₑ ^ (2:ℝ) ∂Clock.spaceTime T) ^ (1/(2:ℝ)) := by
    have hd : Measurable (D p) := h.comp (measurable_prodMk_left (x:=p))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hd.aestronglyMeasurable,ENNReal.toReal_ofNat]
  apply Measurable.ite ((valid_meas.preimage measurable_fst).inter
      (valid_meas.preimage measurable_snd)) _ measurable_const
  change Measurable (fun p => eLpNorm (D p) 2 (Clock.spaceTime T))
  simp_rw [he]
  letI : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  exact ((h.eNorm.pow_const (2:ℝ)).lintegral_prod_right' (ν:=Clock.spaceTime T)).pow_const _

theorem readCost_tri (T : ℝ≥0) (x y z : Cad) :
    readCost T x z ≤ readCost T x y + readCost T y z := by
  classical
  by_cases hx : Valid x
  · by_cases hy : Valid y
    · by_cases hz : Valid z
      · simp only [readCost,hx,hy,hz,and_self,ite_true]
        have he : scan x - scan z = (scan x - scan y) + (scan y - scan z) := by abel
        rw [he]
        exact eLpNorm_add_le (by norm_num)
      · simp [readCost,hz]
    · simp [readCost,hy]
  · simp [readCost,hx]

theorem readCost_ext (x y : Cad) (he : ∀ n : ℕ, readCost n x y = 0) : x = y := by
  classical
  have hv : Valid x ∧ Valid y := by
    by_contra h
    simpa [readCost,h] using he 0
  have hi : ∀ n : ℕ, (scan x) =ᵐ[Clock.spaceTime n] scan y := by
    intro n
    have h := he n
    rw [readCost,if_pos hv] at h
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp h]
      with z hz using sub_eq_zero.mp hz
  have ht : ∀ᵐ t ∂time, Function.leftLim x.val t.toNNReal = Function.leftLim y.val t.toNNReal := by
    have hl := same_left (u:=fun t (_:Unit) => fromPath t x.val)
      (v:=fun t (_:Unit) => fromPath t y.val) (ω:=()) hi
    filter_upwards [hv.1,hv.2,hl] with t h1 h2 h3 using
      FiniteMeasure.toMeasure_injective (h1.trans (h3.trans h2.symm))
  apply Subtype.ext
  funext t
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have ct : Continuous (fun μ : FiniteMeasure ℝ => ∫ z, f z ∂μ) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
  exact le_antisymm (Paths.test_le_of_left_ae x.property y.property ht ct t)
    (Paths.test_le_of_left_ae y.property x.property (ht.mono fun _ e => e.symm) ct t)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u v : Paths.Field Ω} {X Y : Ω → Cad}

theorem scan_agrees {ω : Ω} {x : Cad} (hu : Paths.PredictableField F.predictable u)
    (he : ∀ᵐ t ∂time, (Function.leftLim x.val t.toNNReal).toMeasure =
      Paths.densityMeasure (u t.toNNReal ω)) :
    Valid x ∧ ∀ T, scan x =ᵐ[Clock.spaceTime T] realField u ω := by
  have hv : Valid x := by
    filter_upwards [he,ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht hp
    unfold fromPath
    apply reader_density (samples_limit (Real.toNNReal_pos.mpr hp) x.property)
    change (Function.leftLim x.val t.toNNReal).toMeasure ≪ volume
    rw [ht]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hv,fun T => ?_⟩
  have mx : Measurable (fun z : ℝ × ℝ => (x,z)) := measurable_prodMk_left
  have hm : Measurable (scan x) := scan_meas.comp mx
  have mu : Measurable (realField u ω) := realField_meas hu ω
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm mu)).mpr
  apply ae_restrict_of_ae_restrict_of_subset (show Ioc (0:ℝ) (T:ℝ) ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  filter_upwards [he,hv] with t h1 h2
  have m3 : Measurable (fun y : ℝ => ((t.toNNReal,x.val),y)) := measurable_prodMk_left
  have m4 : Measurable (fun y : ℝ => fromPath t.toNNReal x.val y) := fromPath_measurable.comp m3
  have h3 : Measurable (fun y => (fromPath t.toNNReal x.val y : ℝ≥0∞)) := m4.coe_nnreal_ennreal
  have h4 : Measurable (fun y => (u t.toNNReal ω y : ℝ≥0∞)) := by
    have mp : Measurable (Clock.power u 1 ω) := Clock.measurable_power hu 1 ω
    have mt : Measurable (fun y : ℝ => (t,y)) := measurable_prodMk_left
    have h : Measurable (fun y : ℝ => Clock.power u 1 ω (t,y)) := mp.comp mt
    simpa only [Clock.power,ENNReal.rpow_one] using h
  have h := (withDensity_eq_iff_of_sigmaFinite h3.aemeasurable h4.aemeasurable).mp
    (h2.symm.trans h1)
  filter_upwards [h] with y hy using congrArg (fun a : ℝ≥0 => (a:ℝ)) (ENNReal.coe_injective hy)

/-- Original representatives can be used in the estimate even though the
cost itself only uses the path and is Borel on the whole evaluation space. -/
theorem readCost_eq_gap (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v)
    (hx : Paths.RepresentsLeft P (fun t w => (X w).val t) u)
    (hy : Paths.RepresentsLeft P (fun t w => (Y w).val t) v) :
    ∀ᵐ w ∂P, ∀ T, readCost T (X w) (Y w) = gap u v T w := by
  classical
  filter_upwards [Measure.ae_ae_of_ae_prod hx,Measure.ae_ae_of_ae_prod hy] with w h1 h2
  obtain ⟨hX,gX⟩ := scan_agrees (ω:=w) (x:=X w) hu h1
  obtain ⟨hY,gY⟩ := scan_agrees (ω:=w) (x:=Y w) hv h2
  intro T
  rw [readCost,if_pos ⟨hX,hY⟩]
  exact eLpNorm_congr_ae ((gX T).sub (gY T))

end Unified.Local16.Strong

#check @Unified.Local16.Strong.scan_meas
#print axioms Unified.Local16.Strong.scan_meas
#check @Unified.Local16.Strong.leftMass_meas
#print axioms Unified.Local16.Strong.leftMass_meas
#check @Unified.Local16.Strong.valid_meas
#print axioms Unified.Local16.Strong.valid_meas
#check @Unified.Local16.Strong.readCost_meas
#print axioms Unified.Local16.Strong.readCost_meas
#check @Unified.Local16.Strong.readCost_tri
#print axioms Unified.Local16.Strong.readCost_tri
#check @Unified.Local16.Strong.readCost_ext
#print axioms Unified.Local16.Strong.readCost_ext
#check @Unified.Local16.Strong.scan_agrees
#print axioms Unified.Local16.Strong.scan_agrees
#check @Unified.Local16.Strong.readCost_eq_gap
#print axioms Unified.Local16.Strong.readCost_eq_gap
