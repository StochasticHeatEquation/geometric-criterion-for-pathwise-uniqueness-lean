import Unified.Local16.StrongScan

/- The actual ordered construction is a completion of an extension by a
standard Borel coordinate. Disintegration projects even predicates with
uncountably many times. No measurability of those predicates is presumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Reflect_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity predictable time fromPath fromPath_measurable
  reader_rn samples_limit)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {p : Δ → Ω}
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {X : Ω → Cad}
    {Y : Paths.Process Δ} {u : Paths.Field Ω} {v : Paths.Field Δ}

def Reflects (p : Δ → Ω) (Q : Measure Δ) (P : Measure Ω) : Prop :=
  ∀ R : Ω → Prop, (∀ᵐ w ∂Q, R (p w)) → ∀ᵐ w ∂P, R w

omit [IsProbabilityMeasure P] in
theorem reflects_fst {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    (L : Measure (Ω × B)) [IsProbabilityMeasure L]
    (hp : MeasurePreserving (fun z => z.1) L.completion P) :
    Reflects (fun z => z.1) L.completion P := by
  letI : Nonempty B := ⟨(Classical.choice (nonempty_of_isProbabilityMeasure L)).2⟩
  have hf : L.fst = P := by
    ext S hS
    exact (Measure.map_apply measurable_fst hS).trans (hp.measure_preimage hS.nullMeasurableSet)
  intro R h
  have h' : ∀ᵐ z ∂L.fst ⊗ₘ L.condKernel, R z.1 := by
    rw [Measure.disintegrate]
    exact h
  rw [← hf]
  filter_upwards [Measure.ae_ae_of_ae_compProd h'] with w hw using hw.exists.choose_spec

def track (X : Ω → Cad) : Paths.Process Ω := fun t w => (X w).val t

omit [IsProbabilityMeasure P] in
theorem valid_product (hx : Measurable X) (hv : ∀ᵐ w ∂P, Valid (X w)) :
    Paths.RepresentsLeft P (track X) (leftDensity (track X)) := by
  let M (z : Cad × ℝ) := (leftMass z.1 z.2 : ℝ≥0∞)
  let R (z : Cad × ℝ) := ∫⁻ y, (fromPath z.2.toNNReal z.1.val y : ℝ≥0∞)
  have hm : Measurable M := leftMass_meas.coe_nnreal_ennreal
  have hq : Measurable R := by
    have h : Measurable (fun z : (Cad × ℝ) × ℝ =>
        ((z.1.2.toNNReal,z.1.1.val),z.2)) :=
      ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd
    exact (fromPath_measurable.comp h).coe_nnreal_ennreal.lintegral_prod_right'
  have h (x : Cad) (t : ℝ) (ht : 0 < t) :
      (Function.leftLim x.val t.toNNReal).toMeasure = Paths.densityMeasure (fromPath t.toNNReal x.val)
      ↔ M (x,t) = R (x,t) := by
    let μ := (Function.leftLim x.val t.toNNReal).toMeasure
    let ν := Paths.densityMeasure (fromPath t.toNNReal x.val)
    have hl : ν ≤ μ := (withDensity_congr_ae
      (reader_rn (samples_limit (Real.toNNReal_pos.mpr ht) x.property))).le.trans
        (Measure.withDensity_rnDeriv_le μ volume)
    haveI : IsFiniteMeasure ν := ⟨(hl univ).trans_lt (measure_lt_top μ univ)⟩
    have he : M (x,t) = μ univ := by
      simp only [M,leftMass,show 0 < t from ht,if_true,FiniteMeasure.ennreal_mass,μ]
    have he' : R (x,t) = ν univ := by
      simp only [ν,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ,R]
    rw [he,he']
    exact ⟨fun h => congrArg (fun m : Measure ℝ => m univ) h,
      fun h => (Measure.eq_of_le_of_measure_univ_eq hl h.symm).symm⟩
  have he : ∀ᵐ z ∂P.prod time, M (X z.1,z.2) = R (X z.1,z.2) := by
    have mX : Measurable (fun z : Ω × ℝ => (X z.1,z.2)) :=
      (hx.comp measurable_fst).prodMk measurable_snd
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp mX) (hq.comp mX))).mpr
    filter_upwards [hv] with w hw
    filter_upwards [hw,ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht hp using
      (h _ t hp).mp ht
  filter_upwards [he,Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))] with z hz ht using
    (h _ _ ht).mpr hz

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem reflect_data (hd : Reflects p Q P) (hx : Measurable X) (ha : Adapted F (track X))
    (y : Paths.WeakData Q G a μ Y v) (he : ∀ᵐ w ∂Q, ∀ t, (X (p w)).val t = Y t w) :
    Paths.WeakData P F a μ (track X) (leftDensity (track X)) := by
  refine ⟨ha,hd _ ?_,ae_of_all _ fun w => (X w).property,fun h => hd _ ?_,
    predictable ha,valid_product hx (hd _ ?_)⟩
  · filter_upwards [he,y.initial] with w hw h using (hw 0).trans h
  · filter_upwards [he,y.gaussian h] with w hw hh
    change Continuous (X (p w)).val
    rw [funext hw]
    exact hh
  · filter_upwards [he,Measure.ae_ae_of_ae_prod y.leftDensity] with w hw hy
    refine (scan_agrees (ω:=w) (x:=X (p w)) y.predictable ?_).1
    rw [funext hw]
    exact hy

def SameSections (Q : Measure Δ) (v v' : Paths.Field Δ) :=
  ∀ᵐ w ∂Q, ∀ᵐ t ∂time, ∀ᵐ y ∂(volume : Measure ℝ),
    v t.toNNReal w y = v' t.toNNReal w y

theorem sections_of_data (mp : MeasurePreserving p Q P)
    (x : Paths.WeakData P F a μ (track X) u) (y : Paths.WeakData Q G a μ Y v)
    (he : ∀ᵐ w ∂Q, ∀ t, (X (p w)).val t = Y t w) :
    SameSections Q v (fun t w => u t (p w)) := by
  filter_upwards [he,Measure.ae_ae_of_ae_prod y.leftDensity,
    mp.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod x.leftDensity)] with w hw hy hx
  filter_upwards [hy,hx] with t h₁ h₂
  change (Function.leftLim (X (p w)).val t.toNNReal).toMeasure = _ at h₂
  rw [funext hw] at h₂
  have hv : Measurable (fun z => (v t.toNNReal w z : ℝ≥0∞)) := by
    have h := (Clock.measurable_power y.predictable 1 w).comp (measurable_prodMk_left (x:=t))
    simpa [Function.comp_def,Clock.power] using h
  have hu : Measurable (fun z => (u t.toNNReal (p w) z : ℝ≥0∞)) := by
    have h := (Clock.measurable_power x.predictable 1 (p w)).comp (measurable_prodMk_left (x:=t))
    simpa [Function.comp_def,Clock.power] using h
  have h := (withDensity_eq_iff_of_sigmaFinite hv.aemeasurable hu.aemeasurable).mp
    (h₁.symm.trans h₂)
  exact h.mono fun _ hz => ENNReal.coe_injective hz

end Unified.Local16.Strong

#check @Unified.Local16.Strong.reflects_fst
#print axioms Unified.Local16.Strong.reflects_fst
#check @Unified.Local16.Strong.valid_product
#print axioms Unified.Local16.Strong.valid_product
#check @Unified.Local16.Strong.reflect_data
#print axioms Unified.Local16.Strong.reflect_data
#check @Unified.Local16.Strong.sections_of_data
#print axioms Unified.Local16.Strong.sections_of_data
