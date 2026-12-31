import DS5InputDensity

/-! The two applied implications. After a single uniform choice of constants,
    use any jointly convergent sequence of physical experiments. The same
    regularized input is used in the edit, solution and limit record. -/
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
  {Δ : Type*} [mΔ : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {Y₀ : Paths.Process Δ} {J : Δ → I → ℝ}
  {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
  {Xₙ : ∀ i, Paths.Process (Z i).Ω} {Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω}
  {G : ∀ i, (Z i).Ω → I → ℝ}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}
universe v
variable {σ : ℝ} {ξ₀ R₀ : ℝ → ℝ}
variable {F₀ : Filtration ℝ≥0 mΔ}

variable [F₀.IsComplete Q] [F₀.IsRightContinuous] {u₀ : Paths.Field Δ}
  {W₀ : WhiteNoise Q F₀} {N₀ : MarkedPRM j Q F₀}

theorem by_rows (hα : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (power : k = (3-α)/(2*(α-α*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β)
    (hb : 0 < b) (hA : 0 < A) (hR : 0 < R) (hp : 0 < p₀) (hs : 0 < σ) (hm : 0 < m₀)
    (mesh : Tendsto (fun i => (Z i).h) atTop (𝓝 0))
    (data : ∀ i, (Z i).h < min σ (1/8) →
      CutRun (Z i) μ (Xₙ i) (Tₙ i) α γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b (R⁻¹/2) R (R⁻¹/2) p₀)
    (input : ∀ i, (Z i).h < σ → Available (Z i) (Tₙ i) L m₀)
    (mg : ∀ i, letI := (Z i).m; Measurable (G i))
    (quiet : Quiet Z Tₙ G (R⁻¹/2) R) (law : AtTwo Z Xₙ G Q Y₀ J) :
    TestGap Q (massTwo Y₀) J := by
  have hp' : 0 < R⁻¹ := inv_pos.mpr hR
  have ht : 0 < min σ (1/8) := lt_min hs (by norm_num)
  obtain ⟨hc,hd,M,δ,_,hδ,_,_,all⟩ := uniform hα hγ power scale hH hβ Z Xₙ Tₙ ξ₀ R₀
    hb hA hp' hR (half_pos hp') hp ht data hm (fun i hi => input i (lt_min_iff.mp hi).1)
  exact gap hc hd ((mesh.eventually (gt_mem_nhds hδ)).mono fun i hi => all i (le_of_lt hi))
    mg quiet law

set_option maxHeartbeats 3600000 in
theorem white_application
    (sol : Gaussian.Solution W₀ γ μ Y₀ u₀)
    (hγ : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    (power : k = (3-2)/(2*(2-2*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β) (hb : 0 < b) (hA : 0 < A) (hR : 0 < R)
    (hp : 0 < p₀) (hs : 0 < σ) (hm : 0 < m₀)
    (loss : ∀ J, lossBound J K q A ≤ 1/8)
    (mesh : Tendsto (fun i => (Z i).h) atTop (𝓝 0))
    (V : ∀ i, GaussianAt (Z i))
    (frame : ∀ i, (Z i).h < σ →
      WhiteFrame (Z i) (Xₙ i) (Tₙ i) (V i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ μ)
    (tests : ∀ i, (Z i).h < σ → Rectangle (Z i) (Tₙ i) L m₀)
    (law : AtTwo Z Xₙ
      (fun i => letI := (Z i).m; letI := (Z i).pr; whiteCode (V i))
      Q Y₀ (whiteCode W₀)) :
    detected Q (whiteInput W₀) Y₀ ∧
      WhiteSeparation.{v} γ μ ∧ ¬ Gaussian.PathwiseUnique.{v} γ μ := by
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  letI : ∀ i, IsProbabilityMeasure (Z i).P := fun i => (Z i).pr
  have ha : 1 < (2:ℝ) ∧ (2:ℝ) ≤ 2 := by norm_num
  have ad : RootAux.Admissible 2 γ := ⟨ha.1,ha.2,hγ.1,hγ.2⟩
  have run (i : ℕ) (hi : (Z i).h < min σ (1/8)) :=
    white_run ad scale hb hA hR (lt_min_iff.mp hi).2.le loss (frame i (lt_min_iff.mp hi).1)
  apply white_shared sol
  have input (i : ℕ) (hi : (Z i).h < min σ (1/8)) :=
    available_of_tests (run i hi) (tests i (lt_min_iff.mp hi).1)
  have ht : 0 < min σ (1/8) := lt_min hs (by norm_num)
  refine by_rows ha hγ power scale hH hβ hb hA hR hp ht hm mesh
    (fun i hi => run i (lt_min_iff.mp hi).1) input
    (fun i => measurable_whiteCode (V i)) ?_ law
  exact shifted V mesh ((mesh.eventually (gt_mem_nhds hs)).mono
    fun i h => (frame i h).2.1)

set_option maxHeartbeats 3600000 in
theorem mark_application {B₀ : ℝ}
    (sol : LocalSolution N₀ γ μ Y₀ u₀)
    (hγ : 1 / j.val ≤ γ ∧ γ < 1)
    (power : k = (3-j.val)/(2*(j.val-j.val*γ))) (scale : a = k + 1/2)
    (hH : a < H) (hβ : q * H < β) (hb : 0 < b) (hA : 0 < A) (hR : 0 < R)
    (hp : 0 < p₀) (hs : 0 < σ) (hm : 0 < m₀)
    (loss : ∀ J, lossBound J K q A ≤ 1/8)
    (mesh : Tendsto (fun i => (Z i).h) atTop (𝓝 0))
    (N : ∀ i, PoissonAt j (Z i))
    (frame : ∀ i, (Z i).h < σ →
      MarkFrame (Z i) (Xₙ i) (Tₙ i) (N i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ B₀ μ)
    (tests : ∀ i, (Z i).h < σ → Rectangle (Z i) (Tₙ i) L m₀)
    (law : AtTwo Z Xₙ
      (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (N i))
      Q Y₀ (jumpCode N₀)) :
    detected Q (augment Q (allCounts N₀)) Y₀ ∧
      JumpSeparation.{v} j γ μ ∧ ¬ JumpPathwiseUnique.{v} j γ μ := by
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  letI : ∀ i, IsProbabilityMeasure (Z i).P := fun i => (Z i).pr
  have ha : 1 < j.val ∧ j.val ≤ 2 := ⟨j.property.1,j.property.2.le⟩
  have ad : RootAux.Admissible j.val γ := ⟨ha.1,ha.2,hγ.1,hγ.2⟩
  have run (i : ℕ) (hi : (Z i).h < min σ (1/8)) :=
    marked_run ad scale hb hA hR (lt_min_iff.mp hi).2.le loss (frame i (lt_min_iff.mp hi).1)
  apply jump_shared sol
  have input (i : ℕ) (hi : (Z i).h < min σ (1/8)) :=
    available_of_tests (run i hi) (tests i (lt_min_iff.mp hi).1)
  have ht : 0 < min σ (1/8) := lt_min hs (by norm_num)
  refine by_rows ha hγ power scale hH hβ hb hA hR hp ht hm mesh
    (fun i hi => run i (lt_min_iff.mp hi).1) input
    (fun i => measurable_jumpCode (N i)) ?_ law
  apply one j N B₀ mesh ((mesh.eventually (gt_mem_nhds hs)).mono
    fun i h => (frame i h).2.1) (L:=L) (m₀:=m₀)
  filter_upwards [mesh.eventually (gt_mem_nhds (lt_min hs (by norm_num : (0:ℝ)<1/8)))]
    with i hi
  exact ⟨input i hi,map_of_run (run i hi)⟩

#print axioms by_rows
#print axioms white_application
#print axioms mark_application
end DS5.Grid
