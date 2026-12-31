import Unified.Theory10.StateDensity
import Unified.BridgeDomain

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
open Classical

def spatial_value
    {E : Type*} [Zero E] (U : Set ℝ) (x : ℝ) (r : E) : E :=
  if x ∈ U then r else 0

theorem spatial_map
    {E G : Type*} [Zero E] [Zero G] {U V : Set ℝ} {x : ℝ} {r t : E}
    (h : spatial_value U x r = spatial_value V x t)
    (g : E → G) (hg : g 0 = 0) :
    spatial_value U x (g r) = spatial_value V x (g t) := by
  have e (A : Set ℝ) (y : E) : spatial_value A x (g y) = g (spatial_value A x y) := by
    by_cases h' : x ∈ A <;> simp [spatial_value,h',hg]
  rw [e,e,h]

/-- Equality of the actual coefficients in the integral, including
their deterministic spatial restrictions. -/
def SameCoefficient
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0)
    (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) (V : Set ℝ) (d : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
    spatial_value U p.2 (c p.1 ω p.2) = spatial_value V p.2 (d p.1 ω p.2)

theorem same_coefficient_symm
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {U V : Set ℝ} {c d : ℝ≥0 → Ω → ℝ → ℝ} (h : SameCoefficient P T U c V d) :
    SameCoefficient P T V d U c := by
  filter_upwards [h] with ω hw
  exact hw.mono fun _ e => e.symm

theorem same_coefficient_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S T : ℝ≥0}
    {U V : Set ℝ} {c d : ℝ≥0 → Ω → ℝ → ℝ} (h : SameCoefficient P T U c V d)
    (hS : S ≤ T) :
    SameCoefficient P S U c V d := by
  filter_upwards [h] with ω hw using ae_mono (box_mono hS univ) hw

/-- Truncation is made only in constructing a predictable representative.
No information beyond the given time horizon is required. -/
theorem bounded_coefficient_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) {c : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F c) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ B ∧ (p.2 ∉ U → c p.1 ω p.2 = 0)) :
    ∃ d, Multiplier F U d B ∧ SameCoefficient P T U c U d ∧
      SameCoefficient P T univ c U d := by
  let d : ℝ≥0 → Ω → ℝ → ℝ := fun s ω y =>
    if y ∈ U then min B (max (c s ω y) 0) else 0
  have hd : Multiplier F U d B := by
    refine ⟨?_,hB,?_,?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => c z.1.1 z.1.2 z.2) := hp
      exact Measurable.ite (measurable_snd hu)
        (measurable_const.min (hm.max measurable_const)) measurable_const
    · intro s ω y
      by_cases hy : y ∈ U
      · simp only [d,if_pos hy,Real.norm_of_nonneg (le_min hB (le_max_right (c s ω y) 0))]
        exact min_le_left _ _
      simpa only [d,if_neg hy,norm_zero] using hB
    intro s ω y hy
    exact if_neg hy
  have he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, c p.1 ω p.2 = d p.1 ω p.2 := by
    filter_upwards [h] with ω hw
    filter_upwards [hw] with p h'
    by_cases hy : p.2 ∈ U
    · simp only [d,if_pos hy,max_eq_left h'.1,min_eq_right h'.2.1]
    exact (h'.2.2 hy).trans (if_neg hy).symm
  refine ⟨d,hd,?_,?_⟩
  · filter_upwards [he] with ω hw
    exact hw.mono fun p e => congrArg (spatial_value U p.2) e
  filter_upwards [he] with ω hw
  filter_upwards [hw] with p e
  rw [e]
  by_cases hy : p.2 ∈ U
  · simp [spatial_value,hy]
  simp [spatial_value,hy,hd.supp _ _ _ hy]

theorem mark_spatial_value
    {Ω : Type*} (S : ℝ≥0) (U V : Set ℝ) (H : Ω → ℝ≥0 × ℝ → ℝ)
    (ω : Ω) (r : ℝ≥0) (y z : ℝ) :
    markPart S U V H (ω,r,y,z) =
      if r ∈ Ioc 0 S ∧ z ∈ V then z * spatial_value U y (H ω (r,y)) else 0 := by
  by_cases hy : y ∈ U <;> by_cases hr : r ∈ Ioc 0 S <;> by_cases hz : z ∈ V <;>
    simp [markPart,spatial_value,hy,hr,hz]

theorem same_marked_integrand
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {S : ℝ≥0} {U V B : Set ℝ} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hb : MeasurableSet B) (a : Index) {H G : Ω → ℝ≥0 × ℝ → ℝ}
    (h : testPred F H) (k : testPred F G)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ,
      spatial_value U p.2 (H ω p) = spatial_value V p.2 (G ω p)) :
    markPart S U B H =ᵐ[P.prod (intensity a)] markPart S V B G := by
  have hx := (part_pred (T := S) hu hb h).measurable
  have hy := (part_pred (T := S) hv hb k).measurable
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hx hy)).mpr ?_
  filter_upwards [he] with ω hw
  have he' := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw
  unfold intensity
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hx.comp measurable_prodMk_left) (hy.comp measurable_prodMk_left))).mpr ?_
  unfold timeSpace at he'
  filter_upwards [Measure.ae_ae_of_ae_prod he'] with r hr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := marks a)).ae hr] with p hp
  change markPart S U B H (ω,r,p.1,p.2) = markPart S V B G (ω,r,p.1,p.2)
  rw [mark_spatial_value,mark_spatial_value]
  by_cases e : r ∈ Ioc 0 S ∧ p.2 ∈ B
  · rw [if_pos e,if_pos e]
    exact congrArg (p.2 * ·) (hp ⟨e.1,trivial⟩)
  rw [if_neg e,if_neg e]

theorem same_spatial_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℝ≥0} {U V : Set ℝ} (hu : MeasurableSet U) (hv : MeasurableSet V)
    {H G : ℝ≥0 × ℝ → E}
    (he : ∀ᵐ p ∂box S univ, spatial_value U p.2 (H p) = spatial_value V p.2 (G p)) :
    (∫ p in Ioc 0 S ×ˢ U, H p ∂timeSpace) = ∫ p in Ioc 0 S ×ˢ V, G p ∂timeSpace := by
  rw [← integral_indicator (measurableSet_Ioc.prod hu),
    ← integral_indicator (measurableSet_Ioc.prod hv)]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp he]
    with p hp
  by_cases h : p.1 ∈ Ioc 0 S
  · simpa only [indicator,mem_prod,h,true_and,spatial_value] using hp ⟨h,trivial⟩
  simp [indicator,mem_prod,h]

theorem raw_drive_predictable
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (A : Heat) (S : ℝ≥0) {c u : ℝ≥0 → Ω → ℝ → ℝ}
    (hc : PredictableField F c) (hp : PredictableField F u) :
    Pred F (drive A S c u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  have hk := (A.meas S).comp (ht.prodMk measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    ((Measurable.mul hc hp).smul hk) measurable_const

theorem raw_test_predictable
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ}
    (hc : PredictableField F c) (hp : PredictableField F u) (hf : Measurable f) :
    testPred F (scalarRead (backward c f) u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      stateRead (backward c f) u p.1.1 p.1.2 p.2) :=
    (Measurable.mul hc hp).smul (hf.comp (ht.prodMk measurable_snd))
  exact h.comp (measurable_fst.prodMk measurable_snd.fst)

theorem same_drive_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S : ℝ≥0}
    {U V : Set ℝ} {c d : ℝ≥0 → Ω → ℝ → ℝ} (he : SameCoefficient P S U c V d)
    (A : Heat) (u : ℝ≥0 → Ω → ℝ → ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ,
      spatial_value U p.2 (vecTest (drive A S c u) ω p) =
      spatial_value V p.2 (vecTest (drive A S d u) ω p) := by
  filter_upwards [he] with ω hw
  filter_upwards [hw] with p e
  exact spatial_map e (fun z => if 0 < p.1 then (z * u p.1 ω p.2) • A.atom S p.1 p.2
    else 0) (by simp)

theorem same_test_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S : ℝ≥0}
    {U V : Set ℝ} {c d : ℝ≥0 → Ω → ℝ → ℝ} (he : SameCoefficient P S U c V d)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ,
      spatial_value U p.2 (scalarRead (backward c f) u ω p) =
      spatial_value V p.2 (scalarRead (backward d f) u ω p) := by
  filter_upwards [he] with ω hw
  filter_upwards [hw] with p e
  exact spatial_map e (fun z => (z * u p.1 ω p.2) • f p) (by simp)

/-- Transfer the actual vector noise integral without changing the
integrator, the process X or any sample-space filtration. -/
theorem same_jump_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {S : ℝ≥0} {U V B : Set ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hb : MeasurableSet B) (hz : B ⊆ Ioi 0)
    {A : Heat} {c d u : ℝ≥0 → Ω → ℝ → ℝ}
    (hc : PredictableField F c) (hd : PredictableField F d) (hp : PredictableField F u)
    (he : SameCoefficient P S U c V d) {X : ℝ≥0 → Ω → Space}
    (hx : Jump Conv.basis D (drive A S c u) 0 S (bandSet U B) X) :
    Jump Conv.basis D (drive A S d u) 0 S (bandSet V B) X := by
  refine ⟨hx.1,hx.2.1,?_⟩
  intro i
  have h1 := coord_pred Conv.basis (raw_drive_predictable A S hc hp) i
  have h2 := coord_pred Conv.basis (raw_drive_predictable A S hd hp) i
  have h3 : ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ,
      spatial_value U p.2 (coordTest Conv.basis (drive A S c u) i ω p) =
      spatial_value V p.2 (coordTest Conv.basis (drive A S d u) i ω p) := by
    filter_upwards [same_drive_version he A u] with ω hw
    filter_upwards [hw] with p h
    exact spatial_map h (fun x => ⟪Conv.basis i,x⟫) (inner_zero_right _)
  rw [slice_eq Conv.basis (drive A S d u) i S hz]
  exact (read_jump D Conv.basis hz hx i).congr_field (part_pred hv hb h2)
    (same_marked_integrand hu hv hb a h1 h2 h3)

theorem same_drift_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} (a : Index)
    {U V : Set ℝ} (hu : MeasurableSet U) (hv : MeasurableSet V) (A : Heat)
    {S : ℝ≥0} {c d : ℝ≥0 → Ω → ℝ → ℝ} (he : SameCoefficient P S U c V d)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (M : ℝ) :
    ∀ᵐ ω ∂P, vectorDrift a S U M (drive A S c u) ω =
      vectorDrift a S V M (drive A S d u) ω := by
  filter_upwards [same_drive_version he A u] with ω hw
  unfold vectorDrift
  rw [same_spatial_integral hu hv hw]

theorem cap_pair_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {S : ℝ≥0} {U V : Set ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    {c d u : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ} {M : ℝ}
    (hc : PredictableField F c) (hd : PredictableField F d) (hp : PredictableField F u)
    (he : SameCoefficient P S U c V d) (hf : Measurable f)
    {z r : Ω → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hx : PairAt D U S M f c u z J r) :
    PairAt D V S M f d u z J r := by
  have h1 := raw_test_predictable hc hp hf
  have h2 := raw_test_predictable hd hp hf
  have h3 := same_test_version he u f
  refine ⟨hx.1.congr_field (part_pred hv measurableSet_Ioc h2)
    (same_marked_integrand hu hv measurableSet_Ioc a h1 h2 h3),?_⟩
  filter_upwards [hx.2,h3] with ω hx' hw
  rw [hx']
  unfold tailDrift
  rw [same_spatial_integral hu hv hw]

theorem full_pair_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {S : ℝ≥0} {U V : Set ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V)
    {c d u : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ}
    (hc : PredictableField F c) (hd : PredictableField F d) (hp : PredictableField F u)
    (he : SameCoefficient P S U c V d) (hf : Measurable f)
    {z r : Ω → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hx : FullPair D S U f c u z J r) :
    FullPair D S V f d u z J r := by
  have h1 := raw_test_predictable hc hp hf
  have h2 := raw_test_predictable hd hp hf
  exact ⟨hx.1.congr_field (part_pred hv measurableSet_Ioi h2)
    (same_marked_integrand hu hv measurableSet_Ioi a h1 h2 (same_test_version he u f)),hx.2⟩

end SHEUnified.R2
