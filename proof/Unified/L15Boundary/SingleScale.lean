import Unified.L15Boundary.BuildGrid

/-! The pre-edit grid supplies the uniform rectangle bounds for both signs.
Both paths for an edit are read from the same original experiment. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16
open SHEUnified.BoundaryFive
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

variable {α γ β c C L b h H q d A B p₀ K σ m₁ M ξ R B₀ : ℝ} {N j : ℕ}
variable {μ : State} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {L₀ : ℝ≥0}

def StepSource (α γ β L j₀ c C q H σ m₁ M d A B K : ℝ) (hq : 2 < q)
    (hk : 0 < K) (L₀ : ℝ≥0) (B₀ : ℝ) (μ : State) (j N : ℕ) : Prop :=
  let h := j₀^N
  ∀ ξ R : ℝ, 0 < ξ → 0 < R →
  ∃ (Ω : Type u) (ms : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 ms) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (Z : ClockRoot.Driver P F α) (reg : Fixed α) (X : Paths.Process Ω) (v : Paths.Field Ω),
    Room reg ξ R ∧ SchemePath Z reg.scheme γ μ X v ∧
    ∀ hh : 0 < h, ∀ wt : Weights P F X (power α γ) β L j₀ c C h N hh,
      ∃ rows : Rows.{u,w} (γ:=γ) Z wt (j*N) q H K A σ m₁ M d B hq hk L₀,
        EditEffect Z rows.T (fun i => (rows.p true i).cut) B₀

def Built (α γ β L c C q H σ m₁ M d A B K : ℝ) (hq : 2 < q)
    (hk : 0 < K) (L₀ : ℝ≥0) (B₀ : ℝ) (μ : State) (j N : ℕ) (ξ R : ℝ) : Prop :=
  let h := (s j)^N
  ∃ (Ω : Type u) (ms : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 ms) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (Z : ClockRoot.Driver P F α) (reg : Fixed α) (X : Paths.Process Ω) (v : Paths.Field Ω),
    Room reg ξ R ∧ SchemePath Z reg.scheme γ μ X v ∧
    ∃ (wt : Weights P F X (power α γ) β L (s j) c C h N (pow_pos (s_pos j) N))
      (rows : Rows.{u,w} (γ:=γ) Z wt (j*N) q H K A σ m₁ M d B hq hk L₀),
      EditEffect Z rows.T (fun i => (rows.p true i).cut) B₀

theorem step_with_weights (ok : RootAux.Admissible α γ) (hn : 1 ≤ N)
    (weights : UniformWeights.{u} α γ β L (s j) c C μ)
    (step : StepSource.{u,w} α γ β L (s j) c C q H σ m₁ M d A B K hq hk L₀ B₀ μ j N)
    (hξ : 0 < ξ) (hR : 0 < R) :
    Built.{u,w} α γ β L c C q H σ m₁ M d A B K hq hk L₀ B₀ μ j N ξ R := by
  obtain ⟨ξ₀,R₀,h₀,run⟩ := weights N hn
  obtain ⟨Ω,ms,P,ip,F,fc,rc,Z,reg,X,v,room,sol,make⟩ :=
    step (min ξ ξ₀) (max R R₀) (lt_min hξ h₀) (hR.trans_le (le_max_left ..))
  have bound := le_min_iff.mp room.1
  have room' : Room reg ξ R :=
    ⟨bound.1,fun lt => (Icc_subset_Icc
      (by linarith [le_max_left R R₀]) (by linarith [le_max_left R R₀])).trans (room.2 lt)⟩
  have active : Icc (-R₀) R₀ ⊆ reg.A := by
    rcases ok.upper.eq_or_lt with e|e
    · rw [reg.full e]; exact subset_univ _
    · exact (Icc_subset_Icc (by linarith [le_max_right R R₀])
        (by linarith [le_max_right R R₀])).trans (room.2 e)
  obtain ⟨wt⟩ := run (reg:=reg) bound.2 active sol (pow_pos (s_pos j) N)
  obtain ⟨rows,edit⟩ := make _ wt
  exact ⟨Ω,ms,P,ip,F,fc,rc,Z,reg,X,v,room',sol,wt,rows,edit⟩

theorem exact_mesh (j N : ℕ) : (s j)^N = s (j*N) := by
  unfold s
  rw [pow_mul]


theorem Built.white (ad : RootAux.Admissible α γ) (eq : α = 2)
    (gate : Gates.{u} α γ (s j) C σ m₁ M d A B p₀)
    (hn : 1 ≤ N) (small : (s j)^N ≤ 1/8)
    (one : Built.{u,w} α γ β L c C q H σ m₁ M d A B K hq hk L₀ B₀ μ j N ξ R)
    (U : ℝ) :
    ∃ (z : Stage.{u,w} q H (power α γ+1/2) β K A C hq hk)
      (X : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (G : GaussianAt z),
      z.h = (s j)^N ∧ WhiteExperiment z X T G γ ξ R (power α γ) d U p₀ μ ∧
      Rectangle z T L₀ c := by
  obtain ⟨Ω,ms,P,ip,F,fc,rc,Z,reg,X,v,room,sol,wt,rows,edit⟩ := one
  cases Z with
  | white W =>
    refine ⟨rows.stage ad,X,rows.T,W,rfl,?_,rows.rectangle ad⟩
    refine ⟨rfl,edit,j*N,exact_mesh j N,reg,v,room,sol,?_,?_⟩
    · intro s i me
      exact rows.noise s i (lo:=U⁻¹/2) (hi:=U) me
    · intro i
      exact rows.before (reg:=reg) gate hn rfl (exact_mesh j N) small sol i
  | @marked a D => exact (a.property.2.ne eq).elim

theorem Built.mark (ad : RootAux.Admissible α γ) (a : Stable.Index) (eq : α = a.val)
    (gate : Gates.{u} α γ (s j) C σ m₁ M d A B p₀)
    (hn : 1 ≤ N) (small : (s j)^N ≤ 1/8)
    (one : Built.{u,w} α γ β L c C q H σ m₁ M d A B K hq hk L₀ B₀ μ j N ξ R)
    (U : ℝ) :
    ∃ (z : Stage.{u,w} q H (power α γ+1/2) β K A C hq hk)
      (X : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (G : PoissonAt a z),
      z.h = (s j)^N ∧ MarkExperiment z X T G γ ξ R (power α γ) d U p₀ B₀ μ ∧
      Rectangle z T L₀ c := by
  obtain ⟨Ω,ms,P,ip,F,fc,rc,Z,reg,X,v,room,sol,wt,rows,edit⟩ := one
  cases Z with
  | white W => exact (a.property.2.ne eq.symm).elim
  | @marked a₀ D =>
    have same : a₀ = a := Subtype.ext eq
    subst a
    refine ⟨rows.stage ad,X,rows.T,D,rfl,?_,rows.rectangle ad⟩
    refine ⟨rfl,edit,j*N,exact_mesh j N,reg,v,room,sol,?_,?_⟩
    · intro s i me
      exact rows.noise s i (lo:=U⁻¹/2) (hi:=U) me
    · intro i
      exact rows.before (reg:=reg) gate hn rfl (exact_mesh j N) small sol i

end SHEUnified.PairFive.Separate
