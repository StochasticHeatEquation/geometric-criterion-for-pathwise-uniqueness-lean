import L13SharedGraph
import DotL11Cells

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
set_option maxHeartbeats 1600000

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
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop (Increment gradient_read sum_read)
local notation "PC" => DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.cut

/-- Innovation of the actual stopped equation on the original law. -/
def residual (hD : ValidDomain D) (g : Ω → ℝ → H) (σ : Ω → ℝ≥0)
    (Z : ℝ≥0 → Ω → H) (s t : ℝ≥0) : Ω → H :=
  innovation (heat (domProof D hD) s t)
    (fun ω => OrderChain.Spatial.source (domProof D hD) (s:ℝ) (t:ℝ) (capped σ g ω))
    (Z s) (Z t)

theorem read_formula (h : Formula B hs he T hD g b X Z σ)
    (hst : s ≤ t) (ht : t ≤ T)
    {q : Ω → H} (hq : Measurable[F s] q) (hq2 : MemLp q 2 P) :
    Increment F P s t (fun ω => ⟪q ω,residual hD g σ Z s t ω⟫) := by
  obtain ⟨c,_,hi⟩ := h.increment s t hst ht
  exact gradient_read hst hq hq2 hi.right hi.mem hi.centered

/-- The auxiliary cap enforces the initial, field and source bounds. -/
def common (T : ℝ≥0) (x : Ω → H) (v w : ScalarField Ω)
    (σ : Ω → ℝ≥0) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  min (σ ω) (stop T x v w j ω)

theorem shared_stopped (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hw : Group16Stop.FieldL2 P F T w)
    (heq : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (hle : ∀ ω, σ ω ≤ T) :
    let τ := common T (X 0) v w σ
    (∀ᵐ ω ∂P, ∀ᶠ j in atTop, τ j ω = σ ω) ∧
    ∀ j, IsStoppingTime F (liftTime (τ j)) ∧
      ∃ Z, Formula B hs he T hD g b X Z (τ j) ∧
        Equation B hs he T hD (capped (τ j) g) (stopField (liftTime (τ j)) b) Z ∧
        ∀ s t, s ≤ t → t ≤ T → ∀ q : Ω → H, Measurable[F s] q → MemLp q 2 P →
          Increment F P s t (fun ω => ⟪q ω,residual hD g (τ j) Z s t ω⟫) := by
  dsimp only
  constructor
  · filter_upwards [cover (X 0) u.field hw] with ω hω
    filter_upwards [hω] with j hj
    rw [common,hj,min_eq_left (hle ω)]
  intro j
  have hτ : IsStoppingTime F (liftTime (common T (X 0) v w σ j)) :=
    min_stop hσ (stop_stop u.initial u.field.pred hw.pred T j)
  have hbd : Bound T (X 0) v w (common T (X 0) v w σ j) j :=
    bound j (fun _ => min_le_right ..)
  obtain ⟨Z,hZ⟩ := u.shared_formula hb hw.pred heq hτ hbd
  exact ⟨hτ,Z,hZ,hZ.equation u.density,fun _ _ hst ht _ hq hq2 =>
    read_formula hZ hst ht hq hq2⟩

/-- No bound on the finite-rank data is required at the original cut. -/
theorem at_physical_cut (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hw : Group16Stop.FieldL2 P F T w)
    (heq : SourceRep P T g w)
    {a : Paths.Field Ω} (hp : Paths.PredictableField F.predictable a) (n : ℕ) :
    let τ := common T (X 0) v w (PC a T n)
    (∀ᵐ ω ∂P, ∀ᶠ j in atTop, τ j ω = PC a T n ω) ∧
    ∀ j, IsStoppingTime F (liftTime (τ j)) ∧
      ∃ Z, Formula B hs he T hD g b X Z (τ j) ∧
        Equation B hs he T hD (capped (τ j) g) (stopField (liftTime (τ j)) b) Z ∧
        ∀ s t, s ≤ t → t ≤ T → ∀ q : Ω → H, Measurable[F s] q → MemLp q 2 P →
          Increment F P s t (fun ω => ⟪q ω,residual hD g (τ j) Z s t ω⟫) :=
  shared_stopped u hb hw heq
    (DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.cut_stop hp T n)
    (DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.cut_le a T n)

/-- The gradient is allowed to depend on the past of each cell. -/
theorem read_mesh (h : Formula B hs he T hD g b X Z σ)
    (ht : t ≤ T) {d : ℕ} {l r : Fin d → ℝ≥0} {q : Fin d → Ω → H}
    (hl : ∀ i, s ≤ l i) (hlr : ∀ i, l i ≤ r i) (hr : ∀ i, r i ≤ t)
    (hq : ∀ i, Measurable[F (l i)] (q i)) (hq2 : ∀ i, MemLp (q i) 2 P) :
    Increment F P s t (fun ω => ∑ i, ⟪q i ω,residual hD g σ Z (l i) (r i) ω⟫) :=
  sum_read (Z:=fun i ω => ⟪q i ω,residual hD g σ Z (l i) (r i) ω⟫) hl hr
    (fun i => read_formula h (hlr i) ((hr i).trans ht) (hq i) (hq2 i))

end L11
end AnyRank.Caps
