import SHEUnified.R3.GlobalWindows
import SHEUnified.LayerPath

open MeasureTheory ProbabilityTheory Filter Topology Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {ω : Ω} {f : ℤ → ℝ}
    {X U : ℝ≥0 × Ω → ℤ → ℝ}

theorem window_atom {i : ℤ} {p : Raw} :
    1 ≤ window T N i ω {p} ↔ 1 ≤ N i ω {p} ∧ p.1 ≤ T := by
  rw [window,Measure.restrict_apply' (Source.past_meas T)]
  by_cases h : p.1 ≤ T
  · rw [inter_eq_self_of_subset_left
      (singleton_subset_iff.mpr (show p ∈ Source.past T from h)),and_iff_left h]
  · rw [singleton_inter_eq_empty.mpr (show p ∉ Source.past T from h),measure_empty]
    simp [h]

theorem window_points {p : Mark D} :
    p ∈ points D (positive (window T N)) ω ↔
      p ∈ points D (positive N) ω ∧ time p ≤ (T : ℝ) := by
  change 1 ≤ ((N p.1.val ω).restrict (Source.past T)).restrict positiveAxis {p.2} ↔
    1 ≤ positive N p.1.val ω {p.2} ∧ (p.2.1 : ℝ) ≤ (T : ℝ)
  rw [Measure.restrict_comm axis_meas,NNReal.coe_le_coe]
  exact window_atom (N := positive N)

/-- Simplicity and the cutoff hold on a single event for the entire
positive axis. Integer windows suffice even for random observation times. -/
theorem common_simple [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : ∀ t : ℝ≥0, SitePRM P L t (positive (window t N))) :
    ∀ᵐ ω ∂P, InjOn time (points D (positive N) ω) ∧
      ∀ p ∈ points D (positive N) ω, 0 < p.2.1 ∧ L.ε ≤ p.2.2.1 := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (H n).time_simple,
    ae_all_iff.mpr fun n : ℕ => (H n).legal_ae] with ω hj hl
  constructor
  · intro p hp q hq eq
    obtain ⟨n,hn⟩ := exists_nat_ge p.2.1
    have h : time p ≤ ((n : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hn
    exact hj n (window_points.mpr ⟨hp,h⟩) (window_points.mpr ⟨hq,eq ▸ h⟩) eq
  · intro p hp
    obtain ⟨n,hn⟩ := exists_nat_ge p.2.1
    obtain ⟨ht,hz⟩ := hl n p (window_points.mpr ⟨hp,NNReal.coe_le_coe.mpr hn⟩)
    exact ⟨ht.1,hz⟩

/-- A successful stopped path viewed on the original untruncated record. -/
structure SafeTrace (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw)
    (f : ℤ → ℝ) (X U : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Prop where
  path : Interlaces (scheme L) (pack D f) T time (flow L) (points D (positive N) ω)
    (sample D X ω) (sample D U ω)
  finite : (acceptedSet (scheme L) T time (points D (positive N) ω) (sample D U ω)).Finite
  pos : ∀ s ≤ T, ∀ i ∈ D, 0 ≤ X (s,ω) i
  left : ∀ s ∈ Ioc 0 T, ∀ i ∈ D, Tendsto (fun r => X (r,ω) i) (𝓝[<] s) (𝓝 (U (s,ω) i))

theorem trace_from_layer [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {R : ℝ} {τ : Ω → WithTop ℝ≥0}
    (H : SitePRM P L T (positive (window T N)))
    (C : StoppedChain L T P F (window T N) f R τ X U)
    (init : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, X (0,ω) i = f i)
    (eqn : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → Coordinates L T (window T N) τ X U ω) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω → SafeTrace L T N f X U ω := by
  filter_upwards [layer_interlaces H C init eqn] with ω hh safe
  obtain ⟨hx,hf⟩ := hh safe
  have he : acceptedSet (scheme L) (T : ℝ) time (points D (positive (window T N)) ω)
      (sample D U ω) =
      acceptedSet (scheme L) T time (points D (positive N) ω) (sample D U ω) := by
    ext p
    simp only [acceptedSet,mem_setOf_eq,window_points]
    tauto
  refine ⟨?_,?_,fun s hs => (C.before ω s ((WithTop.coe_le_coe.mpr hs).trans_lt safe)).1,
    fun s hs => C.left ω s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans safe.le)⟩
  · refine ⟨hx.init,?_,?_,?_⟩
    · intro s p hp hs hsp hpt gap
      apply hx.before s p (window_points.mpr ⟨hp,hpt⟩) hs hsp hpt
      rwa [he]
    · intro p hp
      apply hx.jump
      rwa [he]
    · intro s t hs hst ht gap
      apply hx.quiet s t hs hst ht
      rwa [he]
  · rw [← he]
    exact hf

end SHEUnified.R3
