import L13Live
import L13GraphCut

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


/-- Arbitrary stopping cuts, reconstructed from the given localizing
    sequence by completion. -/
theorem graph_cut (W : Driver P F R) : GraphCut W :=
  graph_cut_of_stable W (fun h hσ => h.stopped hσ)

theorem Mild.full_formula (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hw : PredictableField F w) (heq : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (h : Bound T (X 0) v w σ n) :
    ∃ Z, Formula B hs he T hD g b X Z σ :=
  u.formula hb hw heq (graph_local _) (graph_cut _) hσ h

/-- Finite rank comparison with a common bounded predictable coefficient on
    the whole line. The two supplied densities are only jointly measurable
    and adapted. Neither comparison nor solvability for any other data is
    assumed. Time values are the local Itô right sides in Mild.stochastic. -/
theorem finite_rank_order_full
    (B : Brownian P F β) (hs : Smooth e) (he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C)
    (hD : ValidDomain D) (hE : ValidDomain E) (hsub : spatialDomain D ⊆ spatialDomain E)
    (hp : PredictableField F b) (hb : ∀ s ω y, ‖b s ω y‖ ≤ L)
    (u : Mild B hs he T hD g b X v) (z : Mild B hs he T hE k b Y v')
    (mg : Measurable (Function.uncurry g))
    (ag : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), Measurable[F r.toNNReal] (fun ω => g ω r))
    (mk : Measurable (Function.uncurry k))
    (ak : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), Measurable[F r.toNNReal] (fun ω => k ω r))
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω ∧ X 0 ω ≤ Y 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      0 ≤ g ω r ∧ g ω r ≤ k ω r) :
    (∀ t, t ≤ T → ∀ᵐ ω ∂P, 0 ≤ X t ω ∧ X t ω ≤ Y t ω) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p ∧ slice v ω p ≤ slice v' ω p) := by
  have hmul : Multiplier F univ b (max L 0) :=
    ⟨hp,le_max_right _ _,fun s ω y => (hb s ω y).trans (le_max_left _ _),
      fun _ _ y hy => (hy (mem_univ y)).elim⟩
  exact finite_rank_order hmul hsub u z (source_version mg ag u.density)
    (source_version mk ak z.density) (graph_local _) (graph_cut _) hstart hsource

theorem finite_rank_positive_full
    (B : Brownian P F β) (hs : Smooth e) (he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C)
    (hD : ValidDomain D) (hp : PredictableField F b) (hb : ∀ s ω y, ‖b s ω y‖ ≤ L)
    (u : Mild B hs he T hD g b X v)
    (mg : Measurable (Function.uncurry g))
    (ag : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), Measurable[F r.toNNReal] (fun ω => g ω r))
    (hstart : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hsource : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r) :
    (∀ t, t ≤ T → ∀ᵐ ω ∂P, 0 ≤ X t ω) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice v ω p) := by
  have h := finite_rank_order_full B hs he hD hD (Set.Subset.refl _) hp hb u u mg ag mg ag
    (hstart.mono fun _ hx => ⟨hx,le_rfl⟩)
    (hsource.mono fun _ hx => hx.mono fun _ hy => ⟨hy,le_rfl⟩)
  exact ⟨fun t ht => (h.1 t ht).mono fun _ hx => hx.1,
    h.2.mono fun _ hx => hx.mono fun _ hy => hy.1⟩

end AnyRank.Caps
#check AnyRank.Caps.finite_rank_order_full
#check AnyRank.Caps.finite_rank_positive_full
#print axioms AnyRank.Caps.graph_cut
#print axioms AnyRank.Caps.Mild.full_formula
#print axioms AnyRank.Caps.finite_rank_order_full
#print axioms AnyRank.Caps.finite_rank_positive_full
