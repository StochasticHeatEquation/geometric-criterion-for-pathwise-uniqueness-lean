import WeakVersion15
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

theorem weak_active (path : Unified.Paths.WeakData μ F α ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a j T o)
    (ha : 0 < a) (hj : 0 ≤ j) (i : ℕ) {Q : Ω × ℝ → Prop}
    (h : ∀ᵐ z ∂stopped μ (shapeStop X u a j (i+1) T T), Q z) :
    ∀ᵐ z ∂ST μ D.T, z.1 < stop D i z.2 → Q z.swap := by
  have hs := weak_shapeStop_time path ha j (i+1) T T
  rw [stopped] at h
  have e := (ae_restrict_iff' (cut_measurable hs)).mp h
  have h' := e.filter_mono (ae_mono (Measure.prod_mono le_rfl
    (Measure.restrict_mono_set volume (show Ioc 0 D.T ⊆ Ioi 0 from Ioc_subset_Ioi_self))))
  have g : ∀ᵐ z ∂ST μ D.T, (z.1.toNNReal : WithTop ℝ≥0) ≤
      shapeStop X u a j (i+1) T T z.2 → Q z.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h'
  have ht : ∀ᵐ z ∂ST μ D.T, z.1 ∈ Ioc 0 D.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [g,ht,Measure.quasiMeasurePreserving_snd.ae law] with z hz ht ho
  intro act
  apply hz
  rw [stop_eq z.2 (realize ho ha hj).1 path.predictable hj i T,WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe]
  exact le_min (ht.2.trans_eq ho.horizon) act.le


theorem weak_density (path : Unified.Paths.WeakData μ F α ν X u) (T : ℝ≥0) :
    ∀ᵐ o ∂μ, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      (X s.toNNReal o : Measure ℝ) = Unified.Paths.densityMeasure (u s.toNNReal o) := by
  filter_upwards [path.cadlag, Measure.ae_ae_of_ae_prod path.leftDensity] with o hy hu
  filter_upwards [ae_restrict_of_ae (Unified.Mild.current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu] with s he hs
  exact (congrArg FiniteMeasure.toMeasure he).trans hs

theorem weak_regular
    (path : Unified.Paths.WeakData μ F α ν X u) (hT : D.T = T)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o) :
    ∀ᵐ z ∂ST μ D.T, D.m z = ac (field u z) ∧ Measurable (field u z) ∧
      (∀ y, 0 ≤ field u z y) ∧ Integrable (field u z) ∧ Integrable (fun y => field u z y ^ 2) := by
  rw [hT]
  have mr := actual_meas path.predictable
  have me (B : Set ℝ) (mb : MeasurableSet B) :
      ∀ᵐ z ∂ST μ T, D.m z B = ac (field u z) B := by
    apply flip_ae
    · apply measurableSet_eq_fun ((Measure.measurable_coe mb).comp D.m.measurable)
      simp only [ac,withDensity_apply _ mb]
      exact mr.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict B)
    filter_upwards [ver,weak_density path T] with o ho hd
    filter_upwards [hd] with t ht
    rw [ho.1 t,ht]
    simp only [ac,field,Unified.Paths.densityMeasure,ENNReal.ofReal_coe_nnreal]
  have sq : ∀ᵐ z ∂ST μ T, (∫⁻ y, ‖field u z y ^ 2‖ₑ) < ∞ := by
    apply flip_ae
    · exact measurableSet_lt ((mr.pow_const (2:ℕ)).eNorm.lintegral_prod_right') measurable_const
    filter_upwards [ver] with o ho
    have hi := ho.2.isq
    unfold Unified.Clock.spaceTime at hi
    filter_upwards [hi.prod_right_ae] with t ht
    simpa only [en,Real.rpow_two,HasFiniteIntegral] using ht.hasFiniteIntegral
  have hm : ∀ᵐ z ∂ST μ T, IsFiniteMeasure (D.m z) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ver] with z hz
    rw [hz.1 z.1]
    infer_instance
  filter_upwards [me univ MeasurableSet.univ,ae_all_iff.mpr (fun q : ℚ =>
    me (Iic (q:ℝ)) measurableSet_Iic),sq,hm] with z hz hc hs hf
  have hf' : IsFiniteMeasure (ac (field u z)) := ⟨hz ▸ measure_lt_top (D.m z) univ⟩
  have m : Measurable (field u z) := mr.comp (measurable_const.prodMk measurable_id)
  refine ⟨cuts hc,m,fun y => (u z.1.toNNReal z.2 y).2,⟨m.aestronglyMeasurable,?_⟩,
    ⟨(m.pow_const 2).aestronglyMeasurable,hs⟩⟩
  have h := measure_lt_top (ac (field u z)) univ
  rw [ac,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  simpa only [HasFiniteIntegral,Real.eNorm_eq_ofReal_abs,field,abs_of_nonneg (NNReal.coe_nonneg _)] using h
