import L43.DensityWRead

/-! The translated field equation identifies the free solution
for a nonzero adapted input. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


open DensityCut
variable {q r : Emission Ω} {O : Option (ℝ × ℝ)} {hO : ValidDomain O}
    {w : ScalarField Ω} {Z : State Ω}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem white_density_output (hq : Density F P T q) (ξ : Law Ω) (hs : s ≤ T) :
    ∀ᵐ ω ∂P, ⇑(Conv.init s (ξ ω) + sourceVector freeHeat s q ω) =ᵐ[Clock.spaceTime s]
      emitted valid_line45 ξ (noneInserted F) q ω := by
  filter_upwards [initial_source_output hq ξ hs] with ω he
  refine he.trans ?_
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have hpos : ((0 : ℝ≥0) : Impulse.Time) < (p.1.toNNReal : Impulse.Time) :=
    WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hp.1)
  simp only [emitted,white_start,Spread.raw,Spread.early_eval,ite_eq_left hpos,
    show ((0:ℝ≥0) : Impulse.Time).untopA = 0 from rfl,NNReal.coe_zero,sub_zero,
    spread_free_line,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Pi.add_apply,startFlow]
  rw [add_comm]
  rfl

theorem density_white_equation (hy : mixed_states W T valid_line45 ν (noneInserted F) q c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hq : Density F P T q) (hv : evolves W T valid_line45 ν (noneInserted F) q c v)
    (ht : l+h ≤ T) :
    mixed (Shift.white W l) h valid_line45 (Y l) (noneInserted (restart F l))
      (laterSource l q) (later l c) (later l v) := by
  have h0 : mixed W (l+h) valid_line45 ν (noneInserted F) q c v :=
    (evolves_iff W valid_line45 pc hL hc).mp
      ⟨short_mem hv.1 ht,fun _ he => hv.2 _ (he.trans ht)⟩
  have hh : WhiteFree W (l+h) c v Y (fun t => densityStart t (heatTest t) ν q) :=
    fun _ hs => white_reads_density hy pc hL hc hv.1 _ (hs.trans ht)
  have h1 := white_move hh pc hL hc h0.1
    (O := fun ω => Conv.init (l+h) (ν ω) + sourceVector freeHeat (l+h) q ω)
    (R := sourceVector freeHeat (l+h) (afterSource l q))
    (Q := fun ω => Conv.init h (Y l ω) + sourceVector freeHeat h (laterSource l q) ω)
    (fun x => hq.mass.mono fun ω hm => input_pair ν (hm.mono_measure (box_mono ht _)) x)
    (hq.mass.mono fun ω hm => state_vector Y (hm.mono_measure (box_mono ht _)))
  have e : onD (spatialDomain none) c = c := by funext s ω y; simp [onD,spatialDomain]
  have e' : onD (spatialDomain none) (later l c) = later l c := by
    funext s ω y
    simp [onD,spatialDomain]
  unfold White43.mixed Driven at h0 ⊢
  rw [e,show spatialDomain none = univ from rfl,strip_full45] at h0
  rw [e',show spatialDomain none = univ from rfl,strip_full45]
  refine ⟨field_at_cut45 ht hv.1,?_⟩
  filter_upwards [h1,h0.2,white_density_output hq ν ht,
    white_density_output (segment_density ht hq) (Y l) le_rfl] with ω hm he ha hb
  exact move_equation l h ω he ha hb hm

end Unified.Theory11.Restart43
