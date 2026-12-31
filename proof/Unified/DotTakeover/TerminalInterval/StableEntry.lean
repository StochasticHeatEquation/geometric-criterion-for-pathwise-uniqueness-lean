import Unified.DotTakeover.TerminalInterval.MarkedRead
import CappedMild

/-! A second route to single-start convergence accepts the capped mild
identities from L22. The uncapped mesh is supplied internally. -/
noncomputable section
open MeasureTheory Set Filter
open Unified.Local16
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
open Theory12.DC30 (Strip CoversActive covers_all_grids CappedMild stable_pair)
universe v

theorem covering {δ : Stable.Index} {γ : ℝ} (b : Strong.Fixed δ.val)
    (a : RootAux.Admissible δ.val γ) (t : ℝ≥0) :
    ∃ S : Strip, ∀ k, CoversActive (StableMass.models (δ:=δ) b a k) S t := by
  obtain ⟨S,hS⟩ := covers_all_grids t (b.bounded δ.property.2) b.pos a.pos.le a.sub.le
  exact ⟨S,fun k => hS _ (Nat.succ_pos (k+1))⟩

def CappedReads (δ : Stable.Index) (γ : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (N : Stable.MarkedPRM δ P F) (b : Strong.Fixed δ.val)
    (a : RootAux.Admissible δ.val γ) (μ : State) (t : ℝ≥0), 0 < t →
    ∃ (X : Paths.Process Ω) (u : Paths.Field Ω) (S : Strip) (ha : Convex ℝ b.A),
      SchemePath (.marked N) b.scheme γ μ X u ∧
      (∀ k, CoversActive (StableMass.models (δ:=δ) b a k) S t) ∧
      ∀ j, Nonempty
        (CappedMild N S μ t b.A b.ξ γ ha b.pos a.pos.le a.sub.le (X t) j)

theorem grid_of_caps {δ : Stable.Index} {γ : ℝ}
    (h : CappedReads.{v} δ γ) : StableMass.OneGrid.{v} δ γ := by
  intro Ω m P p F c r N b a μ t ht
  obtain ⟨X,u,S,ha,hx,hs,hc⟩ := h N b a μ t ht
  obtain ⟨Z,hz⟩ := StableMass.mesh_exists N b a μ
  have hZ : Theory12.DC30.OnMarkedGrids N b.A b.pos a.pos.le a.sub.le μ Z := hz
  have hread (j : ℕ) : Nonempty (Theory12.DC30.CutRead N S μ.toMeasure t
      (StableMass.atCut Z t) (X t) j) :=
    (hc j).map fun R => (R.lift hs hZ).toRead (NNReal.coe_pos.mpr ht)
  exact ⟨X,u,Z,hx,hz,fun i => stable_pair (NNReal.coe_pos.mpr ht) hread (Theory12.probe i)⟩

theorem marked_at_index {α γ : ℝ} {δ : Stable.Index} (e : α = δ.val)
    (a : RootAux.Admissible α γ) (h : StableMass.OneGrid.{v} δ γ) :
    RealizedMass.{v} α γ := by
  intro Ω m P p F c r d
  cases d with
  | white W => exact False.elim (δ.property.2.ne e.symm)
  | @marked η N =>
    have eq : η = δ := Subtype.ext e
    subst η
    intro b μ ν t ht
    exact StableMass.realized_marked h N b a μ ν t ht

theorem marked_order_one {δ : Stable.Index} {γ : ℝ}
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (h : StableMass.OneGrid.{v} δ γ) :
    OrderOne.{v} δ.val γ := by
  have a : RootAux.Admissible δ.val γ := ⟨δ.property.1,δ.property.2.le,hg,hg'⟩
  exact @Iff.mp _ _ (mass_iff_order_one.{v} a) (@marked_at_index.{v} δ.val γ δ rfl a h)

theorem stable_uniform {δ : Stable.Index} {γ : ℝ}
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (h : StableMass.OneGrid.{v} δ γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} δ.val γ p (R p) :=
  uniform_p δ.property.1 δ.property.2.le hg hg' (marked_order_one hg hg' h)

theorem stable_uniform_of_mild {δ : Stable.Index} {γ : ℝ}
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (h : StableMass.MildInputs.{v} δ γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} δ.val γ p (R p) :=
  stable_uniform hg hg' (StableMass.grid_of_cut (StableMass.cut_of_mild h))

theorem stable_uniform_of_caps {δ : Stable.Index} {γ : ℝ}
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (h : CappedReads.{v} δ γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} δ.val γ p (R p) :=
  stable_uniform hg hg' (grid_of_caps h)

end Unified.TerminalInterval
