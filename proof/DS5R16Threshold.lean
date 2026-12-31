import DS5R16Grid
import DS5R16Extraction
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open Unified.Local17

def Paid (α γ β : ℝ) (μ : State) (L B c C : ℝ) (N : ℕ) (ξ r : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {U : Paths.Process Ω} {f : Paths.Field Ω} {d : ClockRoot.Driver P F α}
      {reg : Fixed α}, Room reg ξ r → SchemePath d reg.scheme γ μ U f →
      ∃ w : Label (B^N) → Ω → ℝ, Earned F P U w (growthHeightExponent α γ) β L B c C N

theorem paid_scales (upper : α ≤ 2) (price : Prices.{u} α γ β μ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ I₀ : ℕ, 3 ≤ I₀ ∧ ∀ I ≥ I₀,
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ ξ r : ℝ, 0 < ξ → 0 < r →
    ∃ ξ' r' : ℝ, 0 < ξ' ∧ ξ' ≤ ξ ∧ r ≤ r' ∧ Paid.{u} α γ β μ L (s I) c C N ξ' r' := by
  obtain ⟨L₀,hL,all⟩ := price
  refine ⟨L₀,hL,?_⟩
  intro L h
  obtain ⟨b₀,hb,get⟩ := all L h
  have van : Tendsto s atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  obtain ⟨I₀,h₀,hi⟩ := ((eventually_ge_atTop (3:ℕ)).and (van.eventually (gt_mem_nhds hb))).exists
  refine ⟨I₀,h₀,?_⟩
  intro I hI
  obtain ⟨c,C,hc,hC,lev⟩ := get (s I) (s_pos I) ((s_anti hI).trans hi.le)
  refine ⟨c,C,hc,hC,?_⟩
  intro N hn ξ r hξ hr
  obtain ⟨ξ₀,R,bnd,win⟩ := lev N hn
  refine ⟨min ξ ξ₀,max r R,lt_min hξ bnd,min_le_left _ _,le_max_left _ _,?_⟩
  intro Ω m P prob F rc fc X x d reg room path
  have contain : Icc (-R) R ⊆ reg.A := by
    rcases upper.lt_or_eq with lt|eq
    · exact (Icc_subset_Icc (neg_le_neg (by linarith [le_max_right r R] :
          R ≤ max r R + 1)) (by linarith [le_max_right r R])).trans (room.2 lt)
    rw [reg.full eq]; exact subset_univ _
  exact win (d:=d) (hξ:=reg.pos) (ho:=reg.interval) (hbnd:=reg.bounded)
    (hf:=reg.full) (room.1.trans (min_le_right _ _)) contain path

theorem mesh_clock {I : ℕ} (hi : 3 ≤ I) (N : ℕ) (hn : 1 ≤ N) :
    0 < s I ^ N ∧ s I ^ N = s (I*N) ∧ s I ^ N ≤ 1/8 := by
  have eq : s I ^ N = s (I*N) := (pow_mul (1/2 : ℝ) I N).symm
  exact ⟨pow_pos (s_pos I) _,eq,eq.le.trans ((s_anti (show 3 ≤ I*N by
    exact hi.trans (Nat.le_mul_of_pos_right I hn))).trans (by norm_num [s]))⟩

theorem mesh_limit {I : ℕ} (hi : 3 ≤ I) :
    Tendsto (fun i : ℕ => s I ^ (i+1)) atTop (𝓝 0) := by
  have lt : s I < 1 := (s_anti hi).trans_lt (by norm_num [s])
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (s_pos _).le lt).comp
    (tendsto_add_atTop_nat 1)

theorem smaller_room {ξ r ξ' r' : ℝ} {reg : Fixed α}
    (a : ξ' ≤ ξ) (b : r ≤ r') (room : Room reg ξ' r') : Room reg ξ r :=
  ⟨room.1.trans a,fun ha => (Icc_subset_Icc (neg_le_neg (by linarith : r+1 ≤ r'+1))
    (by linarith)).trans (room.2 ha)⟩

#print axioms paid_scales
#print axioms mesh_clock
#print axioms mesh_limit
#print axioms smaller_room
end DS5.RealRows
