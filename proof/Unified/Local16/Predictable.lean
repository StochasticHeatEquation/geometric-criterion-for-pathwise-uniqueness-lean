import Unified.Local16.SquareRate
import Unified.Paths
import Unified.PoissonLocalization

/-!
The tilt on the original marked space, localized on (0,τ]. We use precisely
the left density from Paths.PredictableField. All MarkedPRM conclusions in
this file are about the original law. They do not assert independence after
a random change of intensity.
-/

open MeasureTheory Set Filter Unified.Stable
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local16

/-- Data needed from the control in the jump case. Smoothness is used later
in heat testing. The cutoff l is chosen after these data are fixed. -/
structure Control (a : Index) where
  δ : ℝ
  N : ℝ
  γ : ℝ
  K : ℝ
  A : ℝ → ℝ
  S : Set ℝ
  duration : 0 < δ
  height : 0 ≤ N
  admissible : 1 / a.val ≤ γ ∧ γ < 1
  measurable : Measurable A
  support : Function.support A ⊆ S
  support_meas : MeasurableSet S
  finite : volume S ≠ ∞
  bounded : ∀ y, |A y| ≤ K

abbrev timeMeasure : Measure ℝ≥0 := (volume : Measure ℝ).comap NNReal.toReal

theorem time_Ioc (T : ℝ≥0) : timeMeasure (Ioc 0 T) = ENNReal.ofReal (T : ℝ) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [timeMeasure, Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image' hs)
    _ measurableSet_Ioc, NNReal.image_coe_Ioc, Real.volume_Ioc, NNReal.coe_zero, sub_zero]

namespace Control

variable {a : Index} (c : Control a) {l : ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

def cap (l : ℝ) := rateCap a c.δ c.N c.γ c.K l c.S

def field (l : ℝ) (u : Paths.Field Ω) (p : Ω × Point) : ℝ :=
  tilt a c.δ c.N c.γ l (c.A p.2.2.1) (u p.2.1 p.1 p.2.2.1 : ℝ) p.2.2.2

theorem predictable (l : ℝ) (hu : Paths.PredictableField F.predictable u) :
    MarkedPredictable F (c.field l u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have hy : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) := measurable_snd.fst
  exact measurable_tilt a c.δ c.N c.γ l (c.measurable.comp hy)
    (NNReal.continuous_coe.measurable.comp (hm.comp (measurable_fst.prodMk hy)))
    measurable_snd.snd

omit m in
theorem small_cutoffs (u : Paths.Field Ω) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l ∧ ∀ p,
      |c.field l u p| ≤ 1 / 2 ∧ 1 / 2 ≤ 1 + c.field l u p ∧ 1 + c.field l u p ≤ 3 / 2 := by
  filter_upwards [eventually_half a c.duration c.height c.admissible.2 c.K] with l hl
  refine ⟨hl.1, fun p => ?_⟩
  have h : |c.field l u p| ≤ 1 / 2 := hl.2 _ _ _ (c.bounded p.2.2.1) (NNReal.coe_nonneg _)
  exact ⟨h, factor_bounds h⟩

set_option maxHeartbeats 600000 in
theorem section_rate (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (ω : Ω) (t : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ => c.field l u (ω,t,p) ^ 2) (volume.prod (marks a)) ∧
    (∫ p : ℝ × ℝ, c.field l u (ω,t,p) ^ 2 ∂volume.prod (marks a)) ≤ c.cap l := by
  have mu : Measurable (fun y => (u t ω y : ℝ)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    exact NNReal.continuous_coe.measurable.comp (hm.comp (measurable_prodMk_left (x := (t,ω))))
  unfold field cap
  exact square_rate a (A := c.A) (u := fun y => (u t ω y : ℝ)) c.duration c.height c.admissible.2 hl c.support_meas c.finite
    c.measurable mu c.support c.bounded (fun _ => NNReal.coe_nonneg _)

/-- Every bounded stopping time, including its graph, has a deterministic
pathwise energy budget. This step uses no independence or averaging in ω. -/
theorem stopped_energy (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (T : ℝ≥0) (ω : Ω) (hle : τ ω ≤ T) :
    Integrable (fun p : Point => stopped τ (c.field l u) (ω,p) ^ 2) (intensity a) ∧
    (∫ p : Point, stopped τ (c.field l u) (ω,p) ^ 2 ∂intensity a) ≤ (T : ℝ) * c.cap l := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let f : Point → ℝ := fun p => stopped τ (c.field l u) (ω,p) ^ 2
  have mf : Measurable f :=
    (((c.predictable l hu).stopped hτ).measurable.comp
      (measurable_prodMk_left (x := ω))).pow_const (2 : ℕ)
  have hzero (t : ℝ≥0) (h : ¬ (0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω)) :
      (fun p : ℝ × ℝ => f (t,p)) = fun _ => 0 := by
    funext p
    have hn : (ω,t,p) ∉ untilSet τ := h
    simp only [f, stopped, indicator_of_notMem hn, zero_pow (by decide : 2 ≠ 0)]
  have he (t : ℝ≥0) (h : 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω) :
      (fun p : ℝ × ℝ => f (t,p)) = fun p => c.field l u (ω,t,p) ^ 2 := by
    funext p
    have hy : (ω,t,p) ∈ untilSet τ := h
    simp only [f, stopped, indicator_of_mem hy]
  have hi (t : ℝ≥0) : Integrable (fun p : ℝ × ℝ => f (t,p)) (volume.prod (marks a)) := by
    by_cases h : 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω
    · rw [he t h]
      exact (c.section_rate hl hu ω t).1
    · rw [hzero t h]
      exact integrable_zero _ _ _
  have ht : timeMeasure.real (Ioc 0 T) = (T : ℝ) := by
    rw [measureReal_def, time_Ioc]
    exact ENNReal.toReal_ofReal (NNReal.coe_nonneg T)
  rw [← ht]
  refine product_bound_on (μ := timeMeasure) (ν := volume.prod (marks a))
    (f := f) (B := c.cap l) mf (fun _ => sq_nonneg _) hi measurableSet_Ioc
    (by rw [time_Ioc]; exact ENNReal.ofReal_ne_top) ?_
  intro t
  by_cases h : 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ω
  · have ht' : t ∈ Ioc 0 T := ⟨h.1, WithTop.coe_le_coe.mp (h.2.trans hle)⟩
    rw [he t h, indicator_of_mem ht']
    exact (c.section_rate hl hu ω t).2
  · rw [hzero t h, integral_zero]
    exact indicator_nonneg (fun _ _ =>
      (integral_nonneg fun _ => sq_nonneg _).trans (c.section_rate hl hu ω t).2) _

theorem stopped_square (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (T : ℝ≥0) (hle : ∀ ω, τ ω ≤ T) :
    MemLp (stopped τ (c.field l u)) 2 (P.prod (intensity a)) ∧
    (∫ p, stopped τ (c.field l u) p ^ 2 ∂P.prod (intensity a)) ≤ (T : ℝ) * c.cap l := by
  have hm := ((c.predictable l hu).stopped hτ).measurable
  have he (ω) := c.stopped_energy hl hu hτ T ω (hle ω)
  have hb : Integrable (fun _ : Ω => (T : ℝ) * c.cap l) P := integrable_const _
  obtain ⟨hi,hb'⟩ := product_bound (hm.pow_const (2 : ℕ)) (fun _ => sq_nonneg _)
    (fun ω => (he ω).1) hb (fun ω => (he ω).2)
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi, by simpa using hb'⟩

/-- The unbounded time horizon is exhausted by deterministic integer stops. -/
def localization (hl : 0 < l) (hu : Paths.PredictableField F.predictable u) (P : Measure Ω)
    [IsProbabilityMeasure P] : Localization a P F (c.field l u) where
  seq n _ := ((n : ℝ≥0) : WithTop ℝ≥0)
  stop n := isStoppingTime_const F n
  square n := (c.stopped_square hl hu (isStoppingTime_const F n) n (fun _ => le_rfl)).1
  cover t := ae_of_all _ fun _ => by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, WithTop.coe_le_coe.mpr hn.le⟩

end Control
end Unified.Local16
