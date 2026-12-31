import Unified.DotTakeover.TerminalInterval.SeedMass
import MarkedPass

/-! Fixed-time passage using the countable one-system probes from L22.
The left side passes by Fatou. Only the bounded test on the right needs
convergence of expectations. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.TerminalInterval.StableMass
open Theory11 (Model Forever)
open Theory12 (sites seed observe probe joint_weak_subseq continuous_cell fatou_bound)
open Theory12.DC30 (Tests Grids terminal Decreases)

abbrev PathMesh (Ω : Type*) := (k : ℕ) → Ω → Theory11.Path (sites (k+2))
abbrev Models := (k : ℕ) → Theory11.Model (sites (k+2))

def atCut {Ω : Type*} (X : PathMesh Ω) (t : ℝ≥0) : Grids Ω :=
  fun k ω => X k ω t

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {N : Stable.MarkedPRM α P F} {M : Models}
    {X Y : PathMesh Ω} {U V : Ω → FiniteMeasure ℝ}

def MeshPath (N : Stable.MarkedPRM α P F) (M : Models) (μ : FiniteMeasure ℝ)
    (X : PathMesh Ω) : Prop :=
  ∀ k, Forever (M k) N (fun _ => 0) (fun _ => seed (k+2) μ.toMeasure) (X k)

set_option maxHeartbeats 1100000 in
theorem limit_mass (μ ν : FiniteMeasure ℝ) (t : ℝ≥0)
    (hx : MeshPath N M (μ+ν) X) (hy : MeshPath N M μ Y)
    (hX : Tests P (atCut X t) U) (hY : Tests P (atCut Y t) V)
    (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ η, 0 ≤ ψ η) (hd : Decreases ψ) :
    (∫ ω, (((U ω).mass:ℝ) - (V ω).mass) * ψ (V ω) ∂P) ≤
      (ν.mass:ℝ) * ∫ ω, ψ (V ω) ∂P := by
  let A : ℕ → Ω → Bool → FiniteMeasure ℝ := fun k ω i =>
    if i then terminal (atCut X t) k ω else terminal (atCut Y t) k ω
  let B : Ω → Bool → FiniteMeasure ℝ := fun ω i => if i then U ω else V ω
  have data (i : Bool) (j : ℕ × ℕ × ℕ) :
      TendstoInMeasure P (fun k ω => observe (probe j) (A k ω i)) atTop
        (fun ω => observe (probe j) (B ω i)) := by
    cases i
    · exact hY j
    · exact hX j
  obtain ⟨s,_,hs⟩ := joint_weak_subseq (M:=A) (N:=B) data id strictMono_id
  let H := fun z : Bool → FiniteMeasure ℝ => ψ (z false)
  let G := fun z : Bool → FiniteMeasure ℝ =>
    (((z true).mass:ℝ) - (z false).mass) * H z
  have hm : Continuous (fun η : FiniteMeasure ℝ => (η.mass:ℝ)) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
  have ch : Continuous H := ψ.continuous.comp (continuous_apply false)
  have cg : Continuous G := ((hm.comp (continuous_apply true)).sub
    (hm.comp (continuous_apply false))).mul ch
  have mh (k : ℕ) : AEStronglyMeasurable (fun ω => H (A k ω)) P :=
    ((ψ.continuous.comp (continuous_cell (Nat.succ_pos (k+1)))).measurable.comp
      ((((hy k) t).adapted t).mono (F.le t) le_rfl)).aestronglyMeasurable
  have rh : Tendsto (fun k => ∫ ω, H (A (s k) ω) ∂P) atTop (𝓝 (∫ ω, H (B ω) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun _ => mh _)
      ⟨‖ψ‖,Eventually.of_forall fun _ => ae_of_all _ fun _ => ψ.norm_coe_le_norm _⟩ ?_
    exact hs.mono fun _ h => (ch.tendsto _).comp h
  have ih (k : ℕ) : Integrable (fun ω => G (A k ω)) P ∧
      (0 ≤ᵐ[P] (fun ω => G (A k ω))) ∧
      (∫ ω, G (A k ω) ∂P) ≤ (ν.mass:ℝ) * ∫ ω, H (A k ω) ∂P :=
    marked_cell_mass (Nat.succ_pos (k+1)) μ ν (hx k) (hy k) t ψ hp hd
  have hb : Tendsto (fun k => (ν.mass:ℝ) * ∫ ω, H (A (s k) ω) ∂P) atTop
      (𝓝 ((ν.mass:ℝ) * ∫ ω, H (B ω) ∂P)) := tendsto_const_nhds.mul rh
  exact (fatou_bound (F:=fun k ω => G (A (s k) ω)) (f:=fun ω => G (B ω))
    (fun k => (ih (s k)).1) (fun k => (ih (s k)).2.1)
    (hs.mono fun _ h => (cg.tendsto _).comp h)
    hb (Eventually.of_forall fun k => (ih (s k)).2.2)).2

end Unified.TerminalInterval.StableMass
