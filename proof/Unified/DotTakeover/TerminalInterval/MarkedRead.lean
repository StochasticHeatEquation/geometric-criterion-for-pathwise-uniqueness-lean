import Unified.DotTakeover.TerminalInterval.MassLimit
import Unified.DotTakeover.TerminalInterval.MassOnly

/-! Only single-start convergence is used. The two single-start witnesses
are evaluated on the very same N and the same probability space. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.TerminalInterval.StableMass
open Local16 (SchemePath)
open Local16.ClockRoot (Driver)
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (seed probe)
open Theory12.DC30 (markedModel marked_at_vector Strip CutRead MildCut Tests stable_pair)
universe v

def models {δ : Stable.Index} {γ : ℝ} (b : Fixed δ.val) (a : Admissible δ.val γ) :
    Models := fun k => markedModel b.A (Nat.succ_pos (k+1)) b.pos a.pos.le a.sub.le

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {γ : ℝ}

theorem mesh_exists (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val)
    (a : Admissible δ.val γ) (μ : State) :
    ∃ Z : PathMesh Ω, MeshPath N (models (δ:=δ) b a) μ Z := by
  have h (k : ℕ) : 0 ≤ seed (k+2) μ.toMeasure :=
    fun _ => div_nonneg measureReal_nonneg (by positivity)
  choose Z hz _ _ _ _ using fun k => marked_at_vector N (models (δ:=δ) b a k)
    (seed (k+2) μ.toMeasure) (h k)
  exact ⟨Z,hz⟩

/-- An ordinary one-start read at positive time. No paired convergence,
correlation bound or uniform integrability is part of this input. -/
def OneGrid (δ : Stable.Index) (γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val) (a : Admissible δ.val γ)
    (μ : State) (t : ℝ≥0), 0 < t →
    ∃ (X : Paths.Process Ω) (u : Paths.Field Ω) (Z : PathMesh Ω),
      SchemePath (.marked N) b.scheme γ μ X u ∧
      MeshPath N (models (δ:=δ) b a) μ Z ∧ Tests P (atCut Z t) (X t)

/-- L22's same-law cutoff identities. Both reads are required only
individually for a single start, and the strip may depend on the start. -/
def CutInputs (δ : Stable.Index) (γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val) (a : Admissible δ.val γ)
    (μ : State) (t : ℝ≥0), 0 < t →
    ∀ {X : Paths.Process Ω} {u : Paths.Field Ω} {Z : PathMesh Ω},
    SchemePath (.marked N) b.scheme γ μ X u →
    MeshPath N (models (δ:=δ) b a) μ Z →
    ∃ S : Strip, ∀ k, Nonempty (CutRead N S μ.toMeasure t (atCut Z t) (X t) k)

def MildInputs (δ : Stable.Index) (γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (N : Stable.MarkedPRM δ P F) (b : Fixed δ.val) (a : Admissible δ.val γ)
    (μ : State) (t : ℝ≥0), 0 < t →
    ∀ {X : Paths.Process Ω} {u : Paths.Field Ω} {Z : PathMesh Ω},
    SchemePath (.marked N) b.scheme γ μ X u →
    MeshPath N (models (δ:=δ) b a) μ Z →
    ∃ (S : Strip) (ha : Convex ℝ b.A), ∀ k, Nonempty
      (MildCut N S μ.toMeasure t b.A b.ξ γ ha b.pos a.pos.le a.sub.le (atCut Z t) (X t) k)

theorem cut_of_mild (h : MildInputs.{v} δ γ) : CutInputs.{v} δ γ := by
  intro Ω m P p F c r N b a μ t ht X u Z hx hz
  obtain ⟨S,_,hs⟩ := h N b a μ t ht hx hz
  exact ⟨S,fun k => (hs k).map (fun R => R.toRead (NNReal.coe_pos.mpr ht))⟩

theorem grid_of_cut (h : CutInputs.{v} δ γ) : OneGrid.{v} δ γ := by
  intro Ω m P p F c r N b a μ t ht
  obtain ⟨U,hu⟩ := Laplace30.DualOrder.physical_exists (.marked N) b a
  obtain ⟨u,hx⟩ := hu μ
  obtain ⟨Z,hz⟩ := mesh_exists N b a μ
  obtain ⟨S,hs⟩ := h N b a μ t ht hx hz
  exact ⟨U μ,u,Z,hx,hz,fun j => stable_pair (NNReal.coe_pos.mpr ht) hs (probe j)⟩

theorem realized_marked (h : OneGrid.{v} δ γ) (N : Stable.MarkedPRM δ P F)
    (b : Fixed δ.val) (a : Admissible δ.val γ) (μ ν : State)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
      SchemePath (.marked N) b.scheme γ (μ+ν) X u ∧
      SchemePath (.marked N) b.scheme γ μ Y v ∧
      ∀ ψ : State →ᵇ ℝ, (∀ η, 0 ≤ ψ η) → Laplace30.DualOrder.downTest ψ →
        (∫ w, Local16.massDifference X Y w t * ψ (Y t w) ∂P) ≤
          (ν.mass:ℝ) * ∫ w, ψ (Y t w) ∂P := by
  obtain ⟨X,u,A,hx,ha,hA⟩ := h N b a (μ+ν) t ht
  obtain ⟨Y,v,B,hy,hb,hB⟩ := h N b a μ t ht
  refine ⟨X,Y,u,v,hx,hy,?_⟩
  intro ψ hp hd
  exact limit_mass μ ν t ha hb hA hB ψ hp (fun x y le => hd y x le)

end Unified.TerminalInterval.StableMass
