import L43.DensityWPiece

/-! Local and joined uniqueness, including different representatives
of the preceding endpoint and different dominating solutions. -/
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

theorem white_emission_unique
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hu : evolves W T hO ξ (noneInserted F) q c u) (hv : evolves W T hO ν (noneInserted F) q c v)
    (hx : mixed_states W T hO ξ (noneInserted F) q c u X)
    (hy : mixed_states W T hO ν (noneInserted F) q c v Y) (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, onD (spatialDomain O) u p.1 ω p.2 =
      onD (spatialDomain O) v p.1 ω p.2) ∧ ∀ t ≤ T, X t =ᵐ[P] Y t := by
  have hv' : evolves W T hO ξ (noneInserted F) q c v := by
    refine ⟨hv.1,?_⟩
    intro t ht
    filter_upwards [e,hv.2 t ht] with ω he hw
    filter_upwards [hw] with p hp
    rw [hp,emitted,emitted,white_start,white_start,he]
  have hy' : mixed_states W T hO ξ (noneInserted F) q c v Y := by
    refine ⟨hy.1,?_⟩
    intro t ht φ hf
    filter_upwards [e,hy.2 t ht φ hf] with ω he hw
    rw [hw]
    simp only [mixed_read,White43.reading,Pi.add_apply,mix,insertStart,startRead,he]
  have u' := (evolves_iff W hO pc hL hc).mp hu
  have v' := (evolves_iff W hO pc hL hc).mp hv'
  exact ⟨global_box (mixed_unique pc hL hc u' v'),
    fun _ => mixed_states_unique pc hL hc u' v' hx hy'⟩

theorem white_density_unique {w' : ScalarField Ω} {Z' : State Ω} {H H' : GlobalLaw Ω}
    (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (g : Scheduled F P G steps T (whiteDensityLaw W c q) H u w ξ X Z)
    (f : Scheduled F P G steps T (whiteDensityLaw W c q) H' v w' ν Y Z') (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧ ∀ t ≤ T, X t =ᵐ[P] Y t := by
  apply scheduled_unique plan g f e
  intro z _ x y b d A A' eq hb hd
  obtain ⟨_,_,h1,h2,rfl⟩ := hb
  obtain ⟨_,_,h3,h4,rfl⟩ := hd
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  exact white_emission_unique p hL (fun s => hc (z.cut+s)) h1 h3 h2 h4 eq

end Unified.Theory11.Restart43
