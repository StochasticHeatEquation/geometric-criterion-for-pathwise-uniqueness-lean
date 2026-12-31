import L43.SignedRead
import MPDensityRestart

/-! Restart the free line on the actual shifted PRM with a nonzero
adapted density. The cut measure is the original random state Y l. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S s t l h : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory07.Killing (Wiener)
open DensityCut
variable {z : Stage} {w : Field Ω} {Z : State Ω} {W : WhiteNoise P F}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem initial_source_output (hq : Density F P T q) (ξ : Law Ω) (hs : s ≤ T) :
    ∀ᵐ ω ∂P, ⇑(Conv.init s (ξ ω) + sourceVector freeHeat s q ω) =ᵐ[Clock.spaceTime s]
      (startFlow ξ + sourceFlow q) ω := by
  filter_upwards [hq.mass] with ω hm
  have hi := Conv.init_ae s (ξ ω)
  have he : ⇑(sourceVector freeHeat s q ω) =ᵐ[Clock.spaceTime s] sourceFlow q ω :=
    density_output_ae (hq.meas.comp measurable_prodMk_left) (hm.mono_measure (box_mono hs univ))
  rw [spaceTime_eq] at hi he ⊢
  filter_upwards [hi,he,ae_restrict_of_ae (Lp.coeFn_add (Conv.init s (ξ ω))
    (sourceVector freeHeat s q ω))] with p hp hp' ha
  rw [ha,Pi.add_apply,hp,hp']
  rfl

include hu hb hc in
theorem density_full (hl : l+h ≤ T) (hq : Density F P T q)
    (hx : Full D freeHeat (l+h) U c v (startFlow ξ + sourceFlow q))
    (hy : FullFormulas D l U c v (Y l) (heatTest l) (densityStart l (heatTest l) ξ q)) :
    Full (Shift.prm D l) freeHeat h U (rel l c) (rel l v)
      (startFlow (Y l) + sourceFlow (laterSource l q)) := by
  apply sourced_full D hu hb hc hx hy
  intro s hs
  have hls := (add_le_add_right hs l).trans hl
  refine ⟨fun ω => Conv.init (l+s) (ξ ω) + sourceVector freeHeat (l+s) q ω,
    sourceVector freeHeat (l+s) (afterSource l q),
    fun ω => Conv.init s (Y l ω) + sourceVector freeHeat s (laterSource l q) ω,
    initial_source_output hq ξ hls,?_,?_,initial_source_output (segment_density hl hq) (Y l) hs⟩
  · intro x
    filter_upwards [hq.mass] with ω hm
    exact input_pair ξ (hm.mono_measure (box_mono hls univ)) x
  filter_upwards [hq.mass] with ω hm
  exact state_vector Y (hm.mono_measure (box_mono hls univ))

include hu hb in
theorem density_restart (hl : l+h ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hq : Density F P T q)
    (g : StableEvolution D none T c v ξ (originalSources (.density .empty q hq)) Y) :
    Full (Shift.prm D l) freeHeat h univ (rel l c) (rel l v)
      (givenField none (Y l)
        (originalSources (.density .empty (laterSource l q) (segment_density hl hq)))) ∧
    ∀ s ≤ h, FullFormulas (Shift.prm D l) s univ (rel l c) (rel l v) (Y (l+s)) (heatTest s)
      (densityStart s (heatTest s) (Y l) (laterSource l q)) := by
  obtain ⟨d,hd,_,_,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  have hf := on_support D hu hb hl pc hd he g.2.1
  rw [original_sources_field] at hf
  have hp : PredictableField (restart F l) (rel l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  have hx (t : ℝ≥0) (ht : t ≤ T) :
      FullFormulas D t U d v (Y t) (heatTest t) (densityStart t (heatTest t) ξ q) :=
    read_support D hu ht pc hd he hf.1 (g.2.2.2.2.1 t ht).1
  have hy := hx l (le_self_add.trans hl)
  have hz := density_full D hu hb hd hl hq hf hy
  have he' := later_coefficient hl he
  refine ⟨?_,?_⟩
  · rw [original_sources_field]
    exact full_mark_transport (Shift.prm D l) hu hp (later_multiplier l hd).pred
      (same_coefficient_symm he') hz
  intro s hs
  exact read_original (Shift.prm D l) hu (Y := later l Y) hs hp (later_multiplier l hd)
    he' hz.1 (sourced_read D hy (hx _ ((add_le_add_right hs l).trans hl))
      (K := fun φ => sourceRead s (heatTest s φ) (laterSource l q)) (read_split hl hq ξ hs))

end Unified.Theory11.Restart43
