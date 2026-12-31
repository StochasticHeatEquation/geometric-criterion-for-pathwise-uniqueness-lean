import Unified.DotTakeover.V21Noise.Base
import Actual.Layers
import Unified.BridgeVersion

/- Measure identities for the physical Poisson random measure. All test
   windows below use real marks, rather than artificial layer indices. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory Unified.Stable SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology
namespace SHEG14.Selected

def rate (n : ℕ) : Measure Point :=
  ((volume : Measure ℝ).comap NNReal.toReal).prod
    (volume.prod (ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ))))

instance rate_sigma (n : ℕ) : SigmaFinite (rate n) := by
  unfold rate
  have : SigmaFinite ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have : IsFiniteMeasure (ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ))) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    exact ENNReal.ofReal_lt_top
  infer_instance

variable {a : Index} {n : ℕ}

def origin (L : Layer a n) (A : Set Point) :=
  relabel L ⁻¹' A ∩ markSet L

theorem origin_meas (L : Layer a n) {A : Set Point} (hA : MeasurableSet A) :
    MeasurableSet (origin L A) :=
  (relabel_meas L hA).inter (markSet_meas L)

theorem selected_eval (L : Layer a n) (μ : Measure Point)
    {A : Set Point} (hA : MeasurableSet A) : select L μ A = μ (origin L A) := by
  rw [select,Measure.map_apply (relabel_meas L) hA,
    Measure.restrict_apply (relabel_meas L hA)]
  rfl

theorem origin_disjoint (L : Layer a n) {A B : Set Point} (h : Disjoint A B) :
    Disjoint (origin L A) (origin L B) := by
  exact Set.disjoint_left.mpr fun _ hp hq => Set.disjoint_left.mp h hp.1 hq.1

def pull (L : Layer a n) (f : Point → ℝ) := (markSet L).indicator (fun p => f (relabel L p))

theorem pull_integral (L : Layer a n) (μ : Measure Point) (t : ℝ≥0)
    {f : Point → ℝ} (hf : Measurable f) :
    (∫ q in {q : Point | q.1 ≤ t}, f q ∂select L μ) =
    ∫ q in {q : Point | q.1 ≤ t}, pull L f q ∂μ := by
  have ht : MeasurableSet {q : Point | q.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  rw [← integral_indicator ht,select,
    integral_map (relabel_meas L).aemeasurable (hf.indicator ht).aestronglyMeasurable,
    ← integral_indicator (markSet_meas L), ← integral_indicator ht]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ markSet L <;> by_cases hs : q.1 ≤ t <;>
    simp [pull,hq,hs,relabel,indicator]

def marksRead (f : ℝ≥0 → ℝ → ℝ) (T : ℝ≥0) (p : Point) :=
  (Ioc (0:ℝ≥0) T).indicator (fun s => f s p.2.1 * p.2.2) p.1

theorem marksRead_meas {f : ℝ≥0 → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (T : ℝ≥0) :
    Measurable (marksRead f T) := by
  have hm : Measurable (fun p : Point => f p.1 p.2.1 * p.2.2) :=
    (hf.comp (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd
  convert hm.indicator (measurableSet_Ioc (a:=(0:ℝ≥0)) (b:=T) |>.preimage measurable_fst) using 1
  funext p
  simp [marksRead,indicator]

theorem pull_read (L : Layer a n) (f : ℝ≥0 → ℝ → ℝ) (T : ℝ≥0) (p : Point) :
    pull L (marksRead f T) p =
      (Ioc (0:ℝ≥0) T).indicator (fun s => f s p.2.1 * weight L p.2.2) p.1 := by
  by_cases hs : p.1 ∈ Ioc (0:ℝ≥0) T <;> by_cases hz : p.2.2 ∈ L.S <;>
    simp [pull,marksRead,markSet,relabel,weight,hs,hz]

def piece (ν : Measure Point) [SigmaFinite ν] (k : ℕ) (f : Point → ℝ) :=
  (spanningSets ν k).indicator (fun p => max (-(k:ℝ)) (min (k:ℝ) (f p)))

theorem piece_meas {ν : Measure Point} [SigmaFinite ν] (k : ℕ)
    {f : Point → ℝ} (hf : Measurable f) : Measurable (piece ν k f) :=
  (measurable_const.max (measurable_const.min hf)).indicator (measurableSet_spanningSets ν k)

def pieces (L : Layer a n) (ν μ : Measure Point) [SigmaFinite ν] [SigmaFinite μ] (k : ℕ) :=
  origin L (spanningSets ν k) ∪ (spanningSets μ k \ markSet L)

theorem pieces_meas (L : Layer a n) (ν μ : Measure Point) [SigmaFinite ν] [SigmaFinite μ]
    (k : ℕ) : MeasurableSet (pieces L ν μ k) :=
  (origin_meas L (measurableSet_spanningSets ν k)).union
    ((measurableSet_spanningSets μ k).diff (markSet_meas L))

theorem pieces_finite (L : Layer a n) (ν μ : Measure Point) [SigmaFinite ν] [SigmaFinite μ]
    (hl : select L μ = ν) (k : ℕ) : μ (pieces L ν μ k) ≠ ∞ := by
  have hp : μ (origin L (spanningSets ν k)) ≠ ∞ := by
    rw [← selected_eval L μ (measurableSet_spanningSets ν k),hl]
    exact (measure_spanningSets_lt_top ν k).ne
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp,
    ne_top_of_le_ne_top (measure_spanningSets_lt_top μ k).ne
      (measure_mono (Set.diff_subset : spanningSets μ k \ markSet L ⊆ spanningSets μ k))⟩)
    (measure_union_le _ _)

theorem pieces_cover (L : Layer a n) (ν μ : Measure Point) [SigmaFinite ν] [SigmaFinite μ]
    (p : Point) : ∀ᶠ k : ℕ in atTop, p ∈ pieces L ν μ k := by
  by_cases h : p ∈ markSet L
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (show relabel L p ∈ ⋃ k, spanningSets ν k by simp)
    filter_upwards [eventually_ge_atTop k] with j hj
    exact Or.inl ⟨monotone_spanningSets _ hj hk,h⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ k, spanningSets μ k by simp)
    filter_upwards [eventually_ge_atTop k] with j hj
    exact Or.inr ⟨monotone_spanningSets _ hj hk,h⟩

theorem piece_pull (L : Layer a n) (ν μ : Measure Point) [SigmaFinite ν] [SigmaFinite μ]
    (k : ℕ) (f : Point → ℝ) (p : Point) :
    (pieces L ν μ k).indicator (fun q => max (-(k:ℝ)) (min (k:ℝ) (pull L f q))) p =
      pull L (piece ν k f) p := by
  by_cases h : p ∈ markSet L
  · by_cases hs : relabel L p ∈ spanningSets ν k <;>
      simp [pieces,origin,pull,piece,h,hs,indicator]
  · by_cases hs : p ∈ pieces L ν μ k <;> simp [indicator_of_mem,hs,pull,h]

def compensatedPiece (ν : Measure Point) [SigmaFinite ν] (N : Measure Point)
    (f : Point → ℝ) (k : ℕ) (t : ℝ≥0) :=
  (∫ q in {q : Point | q.1 ≤ t}, piece ν k f q ∂N) -
  ∫ q in {q : Point | q.1 ≤ t}, piece ν k f q ∂ν

theorem finite_read (L : Layer a n) (ν μ : Measure Point) [SigmaFinite ν] [SigmaFinite μ]
    (hl : select L μ = ν) (N : Measure Point) {f : Point → ℝ}
    (hf : Measurable f) (k : ℕ) (t : ℝ≥0) :
    compensatedPiece ν (select L N) f k t =
      (∫ q in {q : Point | q.1 ≤ t}, pull L (piece ν k f) q ∂N) -
      ∫ q in {q : Point | q.1 ≤ t}, pull L (piece ν k f) q ∂μ := by
  unfold compensatedPiece
  have hm : Measurable (piece ν k f) := piece_meas k hf
  rw [pull_integral L N t hm]
  have hi := pull_integral L μ t hm
  rw [hl] at hi
  rw [hi]

end SHEG14.Selected
