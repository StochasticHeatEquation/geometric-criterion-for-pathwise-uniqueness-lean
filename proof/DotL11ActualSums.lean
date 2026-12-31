import DotL11Gradient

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
set_option maxHeartbeats 1750000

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



namespace L11
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop (TimeGrid CellGraph projectionSum
  Increment projection_increment)
open Unified.Local16 Unified.Laplace30

def meshResidual (hD : ValidDomain D) (g : Ω → ℝ → H) (σ : Ω → ℝ≥0)
    (Z : ℝ≥0 → Ω → H) (p : TimeGrid s t) (i : Fin p.count) :=
  residual hD g σ Z (p.left i) (p.right i)

theorem mesh_graph (h : Formula B hs he T hD g b X Z σ) (ht : t ≤ T)
    (p : TimeGrid s t) :
    CellGraph P F p (meshResidual hD g σ Z p) := by
  intro i
  obtain ⟨c,_,hi⟩ := h.increment (p.left i) (p.right i) (p.ordered i.val i.isLt)
    ((p.node_le _ i.isLt).trans ht)
  exact ⟨profile e hs he,driver B hs he,c,hi⟩

variable {α γ K ε A δ : ℝ} {r : Regularization α} {J : ClockRoot.Driver P F α}
  {Y₀ : Paths.Process Ω} {a : Paths.Field Ω} {μ : Unified.Laplace30.State}
local notation "PC" => DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.cut

theorem stopped_exponential_sums (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hw : Group16Stop.FieldL2 P F T w)
    (heq : SourceRep P T g w) (sol : SchemePath J r.scheme γ μ Y₀ a)
    (hk : 0 < K) (hd : 0 < δ) (n : ℕ) :
    let τ := common T (X 0) v w (PC a T n)
    (∀ᵐ ω ∂P, ∀ᶠ j in atTop, τ j ω = PC a T n ω) ∧
    ∀ j, ∃ Z, Formula B hs he T hD g b X Z (τ j) ∧
      Equation B hs he T hD (capped (τ j) g) (stopField (liftTime (τ j)) b) Z ∧
      ∀ s t, t ≤ T → ∀ p : TimeGrid s t,
        CellGraph P F p (meshResidual hD g (τ j) Z p) ∧
        Increment F P s t
          (projectionSum K ε A δ T Y₀ p (meshResidual hD g (τ j) Z p)) := by
  obtain ⟨he,hz⟩ := at_physical_cut u hb hw heq (scheme_data sol).predictable n
  refine ⟨he,fun j => ?_⟩
  obtain ⟨_,Z,hZ,hE,_⟩ := hz j
  refine ⟨Z,hZ,hE,fun _ _ ht p => ?_⟩
  have hg := mesh_graph hZ ht p
  exact ⟨hg,projection_increment sol hk hd ht hg⟩

end L11
end AnyRank.Caps
