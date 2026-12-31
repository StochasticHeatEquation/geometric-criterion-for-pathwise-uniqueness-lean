import DS5R17Bundle
import DS5R17Ticket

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

open SHEUnified.Group19.Killed (Right FixedPull)
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

open DS5.WhitePush (up down score cell)
open DS5.Ordered
open DS5.Gate09 (selected)
open Unified.DotTakeover.Zoom (flag)
variable {X : Paths.Process (WhiteSpace W)} {τ : ℝ≥0} {y : ℝ} {w₁ : WhiteSpace W → ℝ}

set_option maxHeartbeats 1300000

def allSpace (ξ : ℝ) (pos : 0 < ξ) : Fixed 2 :=
  ⟨ξ,pos,Set.univ,ordConnected_univ,fun h => (lt_irrefl _ h).elim,fun _ => rfl⟩

theorem one_table {ξ ξ₀ : ℝ} {Ω' : Type} [m' : MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F' : Filtration ℝ≥0 m'}
    [F'.IsComplete P'] [F'.IsRightContinuous] (V : WhiteNoise P' F')
    (evolve : Evolve γ) (signals : Signals γ L B C ξ₀ b A R p₀)
    (hξ : 0 < ξ) (h₀ : 0 < ξ₀) (hn : 1 ≤ N) (clk : B^N = s J)
    (small : s J ≤ 1/8) (ha : 0 ≤ A) (hb : 0 < b) (hp : 0 < p₀) (hr : 0 < R)
    (hc : 0 < C) (hH : growthHeightExponent 2 γ + 1/2 < H) :
    WhiteTable V γ μ q H β K A L B C b p₀ R hq hk N J ξ := by
  let k := growthHeightExponent 2 γ
  let level := ξ₀ * (s J)^k
  have pos : 0 < level := mul_pos h₀ (Real.rpow_pos_of_pos (s_pos _) _)
  let reg := allSpace (min ξ level) (lt_min hξ pos)
  have room : Room reg level 1 := ⟨min_le_right _ _, fun h => (lt_irrefl _ h).elim⟩
  refine ⟨reg,min_le_left _ _,?_⟩
  intro X x sol v e
  let l := fun i => Classical.choice (signals N J hn clk V reg sol room e H hq hk i)
  apply assemble small ha l
  exact fun i => evolve V sol hq hk small ha hb hp hr hc hH (l i)

theorem gaussian_rows (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (evolve : Evolve γ) :
    GaussianRows γ ρ := by
  intro μ _ Ω m P pr F fc rc W r β q H hr hu hlow hhigh hq hH hβ L hL
  refine ⟨L,le_rfl,?_⟩
  intro I hI
  refine ⟨I,le_rfl,?_⟩
  intro C hc
  have hs : s I < 1 := (s_anti hI).trans_lt (by norm_num [s])
  obtain ⟨ξ₀,b,A,R,p₀,h₀,hb,ha,hR,hp,pay⟩ := physical_tickets hL hg (s_pos I) hs hc
  refine ⟨b,A,hb,ha,?_⟩
  intro K hK
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hk,R,p₀,le_rfl,hp,?_⟩
  intro n
  refine ⟨n+1,le_rfl,?_⟩
  intro ξ hξ
  have clk := mesh_clock hI (n+1) (by omega)
  exact one_table W evolve (pay A le_rfl) hξ h₀ (by omega) clk.2.1
    (clk.2.1 ▸ clk.2.2) ha.le hb hp hR hc hH

theorem white_of_evolution {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (gain : UnitGain.{0} 2 γ)
    (evolve : Evolve γ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y :=
  white_of_tables hg witness hr gain (gaussian_rows hg evolve)

end DS5.RealRows
