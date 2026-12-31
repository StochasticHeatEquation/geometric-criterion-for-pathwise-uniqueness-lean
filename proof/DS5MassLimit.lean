import DS5JointGap

/-! The stable application needs weak convergence of the joint pair
    (terminal total mass, complete count record). It never asks for
    uniform integrability of terminal masses or continuity of evaluation
    at 2 on the full cadlag space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open scoped BoundedContinuousFunction
variable {I : Type*} [Countable I]
  {Δ : Type*} [MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {Y₀ : Paths.Process Δ} {J : Δ → I → ℝ}
  {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
  {Xₙ : ∀ i, Paths.Process (Z i).Ω} {Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω}
  {G : ∀ i, (Z i).Ω → I → ℝ}


def MassLimit (Z : ℕ → Stage.{u,w} q H a β K A D hq hk)
    (Xₙ : ∀ i, Paths.Process (Z i).Ω) (G : ∀ i, (Z i).Ω → I → ℝ)
    (Q : Measure Δ) [IsProbabilityMeasure Q] (Y₀ : Paths.Process Δ) (J : Δ → I → ℝ) : Prop :=
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  ∀ f : (ℝ × (I → ℝ)) →ᵇ ℝ,
    Tendsto (fun i => ∫ x, f (massTwo (Xₙ i) x,G i x) ∂(Z i).P) atTop
      (𝓝 (∫ x, f (massTwo Y₀ x,J x) ∂Q))

theorem atTwo_to_mass (h : AtTwo Z Xₙ G Q Y₀ J) : MassLimit Z Xₙ G Q Y₀ J :=
  mass_law h

set_option maxHeartbeats 3200000 in
theorem gap_of_mass (hc : 0 < V*m₀) (hd : 0 < c*(1/2:ℝ)^H)
    (ok : ∀ᶠ i in atTop, Certified (Z i) (Xₙ i) (Tₙ i) μ c C V M m₀ L)
    (mg : ∀ i, letI := (Z i).m; Measurable (G i))
    (quiet : Quiet Z Tₙ G c C) (law : MassLimit Z Xₙ G Q Y₀ J) :
    TestGap Q (massTwo Y₀) J := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ok
  let a := fun n => n+k
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  letI : ∀ i, IsProbabilityMeasure (Z i).P := fun i => (Z i).pr
  have all (i : ℕ) := hk (a i) (Nat.le_add_left k i)
  have term := fun i => (all i).1
  have ready := fun i => (all i).2
  unfold Ready at ready
  choose n e σ he using ready
  refine gap_of_joint_limit (l:=atTop) (Ω:=fun i => (Z (a i)).Ω)
    (P:=fun i => (Z (a i)).P) (V:=fun i => massTwo (Xₙ (a i))) (N:=n)
    (m:=(μ.mass:ℝ)) (B:=Real.sqrt M) e (fun i => G (a i)) hc hd L.coe_nonneg
    (fun i => (term i).1) (fun i => ae_of_all _ fun x => NNReal.coe_nonneg _)
    (fun i => (term i).2.1) (fun i => (term i).2.2.le)
    (fun i => (he i).2.1) (fun i => (he i).2.2.2.1) (fun i => (he i).2.2.1)
    (fun i => (he i).2.2.2.2.1) (fun i => (he i).2.2.2.2.2)
    (fun i => mg (a i)) ?_ (fun f => (law f).comp ha)
  intro j ε hε
  filter_upwards [ha.eventually (quiet j ε hε)] with i hi
  intro t
  have row := (he i).1 t
  have sub := Measure.restrict_mono row.sub (le_refl (Z (a i)).P)
  filter_upwards [ae_mono sub (hi (σ i t))] with x hx
  intro win
  rw [row.same]
  exact hx (row.event win)


#print axioms MassLimit
#print axioms atTwo_to_mass
#print axioms gap_of_mass
end DS5.Grid
