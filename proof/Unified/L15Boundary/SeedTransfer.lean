import Unified.L15Boundary.MeasuredStart

/-! Local consumers of the external success estimate. Its killed mean,
supermartingale, martingale and regularization estimates are not proved
here. They are needed to discharge UsesTransfer for these actual trials. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k c C c₂ C₂ : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {N : ℝ≥0 → Ω → E} {sol : Family E} {μ : State}
    {L : Laws E} {ρ : Measure E} {f : Reader E}
    {α γ ξ R : ℝ} {reg : Fixed α}

def Room (reg : Fixed α) (ξ R : ℝ) : Prop :=
  reg.ξ ≤ ξ ∧ (α < 2 → Icc (-(R+1)) (R+1) ⊆ reg.A)

def CenterRoom (reg : Fixed α) (x ξ R : ℝ) : Prop :=
  0 < reg.ξ ∧ reg.ξ ≤ ξ ∧
  (α < 2 → Icc (-R) R ⊆ (fun y => x+y) ⁻¹' reg.A) ∧
  (α = 2 → (fun y => x+y) ⁻¹' reg.A = univ)

theorem Room.at_label (room : Room reg ξ R) (d : Trial P F q H a K A h) :
    CenterRoom reg d.x ξ R := by
  refine ⟨reg.pos,room.1,fun h => active_center d.tx.2.2 (room.2 h),?_⟩
  intro e
  rw [reg.full e,preimage_univ]

/-- The external estimate still has to be instantiated with the
original return hypothesis, the killed construction and its survival
mean. All ordinary restart and normalized exit premises are explicit. -/
def UsesTransfer (d : Trial P F q H a K A h) (μ : State) (X : Paths.Process Ω)
    (θ η : Ω → Ω) (N : ℝ≥0 → Ω → E) (sol : Family E)
    (reg : Fixed α) (ξ R k b c C c₂ C₂ : ℝ) : Prop :=
  ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] (L : Laws E) [IsMarkovKernel L] (f : Reader E),
    RepresentsFamily sol ρ L f →
    CenterRoom reg d.x ξ R →
    OrderedRestart P F d.t d.cut μ X θ η (N d.t) ρ f →
    MeasuredStart d X θ η k b → Transferred d X θ η c C c₂ C₂

structure SourceLabel (p n : Trial P F q H a K A h) (μ : State) (X : Paths.Process Ω)
    (N : ℝ≥0 → Ω → E) (sol : Family E) (reg : Fixed α) (θ η : Ω → Ω)
    (δ : Ω → State) (ξ R k b c C c₂ C₂ : ℝ) : Prop where
  edit : Swap P F p.t (N p.t) p.cut n.cut θ η
  exit : ExitData p X θ id δ b
  minusMass : ∀ᵐ w ∂P, ∀ v : ℝ≥0, v ≤ 2-n.t →
    n.M (v+n.t) w = gapAt n.cut X n.t id η v w
  profile : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w)
  plus : UsesTransfer p μ X θ id N sol reg ξ R k b c C c₂ C₂
  minus : UsesTransfer n μ X id η N sol reg ξ R k b c C c₂ C₂

theorem SourceLabel.use [IsProbabilityMeasure ρ] [IsMarkovKernel L]
    (s : SourceLabel p n μ X N sol reg θ η δ ξ R k b c C c₂ C₂)
    (hb : 0 < b) (hh : 0 < h) (time : n.t = p.t) (centre : n.x = p.x)
    (room : Room reg ξ R) (family : RepresentsFamily sol ρ L f) :
    AtLabel p n μ X N ρ f θ η δ b c C c₂ C₂ := by
  have neg := backward_profile s.edit time centre s.profile
  refine ⟨s.edit,s.exit,s.minusMass,?_,?_⟩
  · intro exit ord
    exact s.plus ρ L f family (room.at_label p) ord (exit.measured hb hh s.profile ord)
  · intro exit ord
    exact s.minus ρ L f family (room.at_label n) ord (exit.measured hb hh neg ord)

end SHEUnified.PairFive.Restart
