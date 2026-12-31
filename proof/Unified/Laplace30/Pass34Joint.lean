import Unified.Laplace30.Pass34Read
import Unified.Laplace30.Pass34Cell
import DM34FromLine

/-! Physical lattices on the same driver for an arbitrary countable
family of starts. Joint limits hold for all versions, even when two
equal starting measures are assigned different versions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Pass
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (sites seed SiteEquation zeroOutside cellMeasure)
open Theory12.DC30 (horizon horizon_pos horizon_cofinal)
open Unified.Laplace30.DualOrder.Lattice (Profile cone vector_mem)
set_option maxHeartbeats 460000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}

open Theory12 (observe probe continuous_cell joint_weak_in_probability joint_weak_subseq)
open Local16 (SchemePath)
open Theory12.DC30 (JumpFamily)
universe w
variable {ι : Type v} [Countable ι] {μ : ι → State} {U : State → Paths.Process Ω}
    {V : ι → Paths.Process Ω} {B : JumpFamily ι Ω} {T : ℝ≥0}

def Common (d : Driver P F α) (b : Fixed α) (a : Admissible α γ)
    (μ : ι → State) (B : JumpFamily ι Ω) : Prop :=
  ∀ i k, Solves (seed (k+2) (μ i)) (B i k) d b a

def Ordinary (d : Driver P F α) (b : Fixed α) (γ : ℝ)
    (μ : ι → State) (V : ι → Paths.Process Ω) : Prop :=
  ∀ i, ∃ v, SchemePath d b.scheme γ (μ i) (V i) v

def measures (B : JumpFamily ι Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) (i : ι) : State :=
  cellMeasure (Nat.succ_pos (n+1)) (B i n ω T)

omit [F.IsComplete P] [Countable ι] in
theorem selected (h : ActualGrids Y d b a) (μ : ι → State) :
    Common d b a μ (fun i k => path Y k (start k (μ i))) :=
  fun i k => realizes_seed h k (μ i)

theorem Common.ordered (h : Common d b a μ B) :
    ∀ᵐ ω ∂P, ∀ i k t, 0 ≤ B i k ω t ∧
      ∀ j, seed (k+2) (μ i) ≤ seed (k+2) (μ j) → B i k ω t ≤ B j k ω t := by
  have hp (i k) := (h i k).nonneg
    (fun _ => div_nonneg measureReal_nonneg (mesh_pos k).le)
  have ho (i k j) : ∀ᵐ ω ∂P,
      seed (k+2) (μ i) ≤ seed (k+2) (μ j) → ∀ t, B i k ω t ≤ B j k ω t := by
    by_cases he : seed (k+2) (μ i) ≤ seed (k+2) (μ j)
    · exact ((h i k).order (h j k) he).mono fun _ e _ => e
    exact ae_of_all _ fun _ e => (he e).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hp i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ae_all_iff.mpr (ho i k)]
    with ω h1 h2 i k t
  exact ⟨h1 i k t,fun j e => h2 i k j e t⟩

theorem Common.same (h : Common d b a μ B) (g : ActualGrids Y d b a) :
    ∀ᵐ ω ∂P, ∀ i k, B i k ω = path Y k (start k (μ i)) ω :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    (h i k).unique (realizes_seed g k _)

theorem Common.probes (h : Common d b a μ B) (g : ActualGrids Y d b a)
    (p : Physical d b γ U) (pass : GridPass P U T Y) (v : Ordinary d b γ μ V)
    (i : ι) (j : ℕ × ℕ × ℕ) :
    TendstoInMeasure P (fun n ω => observe (probe j) (measures B T n ω i))
      atTop (fun ω => observe (probe j) (V i T ω)) := by
  obtain ⟨u,hu⟩ := p (μ i)
  obtain ⟨w,hw⟩ := v i
  have e := Local16.Strong.pathwise_unique (d:=d) (b:=b) hu hw
  refine (pass.probes (μ i) j).congr ?_
    (e.mono fun _ he => congrArg (observe (probe j)) (he.1 T))
  intro n
  filter_upwards [h.same g] with ω hz
  unfold measures
  rw [hz i n]
  rfl

theorem Common.subseq (h : Common d b a μ B) (g : ActualGrids Y d b a)
    (p : Physical d b γ U) (pass : GridPass P U T Y) (v : Ordinary d b γ μ V)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => measures B T (s (r n)) ω) atTop (𝓝 (fun i => V i T ω)) :=
  joint_weak_subseq (M := measures B T) (N := fun ω i => V i T ω)
    (h.probes g p pass v) s hs

theorem Common.joint (h : Common d b a μ B) (g : ActualGrids Y d b a)
    (p : Physical d b γ U) (pass : GridPass P U T Y) (v : Ordinary d b γ μ V)
    {E : Type w} [PseudoMetricSpace E] {ψ : (ι → State) → E} (hc : Continuous ψ) :
    TendstoInMeasure P (fun n ω => ψ (measures B T n ω)) atTop
      (fun ω => ψ (fun i => V i T ω)) := by
  refine joint_weak_in_probability (M := measures B T) (N := fun ω i => V i T ω)
    (h.probes g p pass v) hc ?_
  intro n
  have hm : Measurable (fun ω i => vector n (Y n (start n (μ i)) T ω)) :=
    Measurable.of_eval fun i => pass.measurable (μ i) n
  have hd : Continuous (fun z : ι → sites (n+2) → ℝ =>
      ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (z i))) :=
    hc.comp (continuous_pi fun i => (continuous_cell _).comp (continuous_apply i))
  refine (hd.comp_stronglyMeasurable hm.stronglyMeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [h.same g] with ω he
  refine congrArg ψ (funext fun i => ?_)
  unfold measures
  rw [he i n]
  rfl

end Unified.Laplace30.DualOrder.Pass
