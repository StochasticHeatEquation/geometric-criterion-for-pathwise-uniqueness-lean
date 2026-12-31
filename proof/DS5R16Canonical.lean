import DS5R16Actual

/-! In the marked case the cutoff can be strengthened further, on the
    same canonical driver. An actual strong path and the point edit are
    both constructed here. -/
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

open DS5.Config (Sample driver)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17

def PhysicalTable (j : Stable.Index) (γ : ℝ) (μ : State)
    (q H β K A L B C b p₀ ε : ℝ) (hq : 2 < q) (hk : 0 < K) (he : 0 < ε)
    (N J : ℕ) (ξ r : ℝ) : Prop :=
  let k := growthHeightExponent j.val γ
  ∃ reg : Fixed j.val, Room reg ξ r ∧
    ∀ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j)),
      MarkedPath (driver j) reg.scheme γ μ X x →
      ∀ v : Label (B^N) → Sample j → ℝ,
        Eligible (DS5.Config.F j) X v k β L B C N →
        ∃ (hh : 0 < B^N) (g : Actual j q H (k+1/2) K A (B^N) v hh J hq hk C ε he),
          g.linked X k b p₀

theorem physical_scale {ε ξ r : ℝ} {he : 0 < ε} {J : ℕ}
    (ad : RootAux.Admissible j.val γ) (pos : 0 < B^N) (small : B^N ≤ 1/8)
    (phy : PhysicalTable j γ μ q H β K A L B C b p₀ ε hq hk he N J ξ r) :
    MarkedScale.{0} j γ μ q H β K A L B C b p₀ (1+ε) hq hk 1 N J ξ r := by
  obtain ⟨reg,room,get⟩ := phy
  obtain ⟨ρ,pr,M,km,f,rep,_⟩ := marked_family.{0} j reg ad
  have path := DS5.Final.marked_path (driver j) μ reg.regular ad rep
  have produced : ∃ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j)),
      MarkedPath (driver j) reg.scheme γ μ X x := ⟨_,_,path⟩
  obtain ⟨X,x,sol⟩ := produced
  refine ⟨Sample j,inferInstance,DS5.Config.probLaw j,inferInstance,
    DS5.Config.F j,inferInstance,inferInstance,driver j,reg,X,x,pos,room,sol,?_⟩
  intro v ev
  obtain ⟨hh,g,ok⟩ := get X x sol v ev
  exact ⟨g.θ,g.field small,g.mark small,g.opening small ok⟩

def Tables (j : Stable.Index) (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent j.val γ
  let a := k+1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
      ∀ L₀ : ℝ, 0 < L₀ → ∃ L ≥ L₀, ∀ I₀ : ℕ, 3 ≤ I₀ → ∃ I ≥ I₀,
      ∀ C : ℝ, 0 < C → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ (K : ℝ) (hk : 0 < K) (ε p₀ : ℝ) (he : 0 < ε), K₀ ≤ K ∧ 0 < p₀ ∧
        ∀ n : ℕ, ∃ N ≥ n+1, ∀ ξ r : ℝ, 0 < ξ → 0 < r →
          PhysicalTable j γ μ q H β K A L (s I) C b p₀ ε hq hk he N (I*N) ξ r

theorem finite_of_tables (ad : RootAux.Admissible j.val γ)
    (steps : Tables j γ ρ μ) : MarkedFinite.{0} j γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ L₀ hl
  obtain ⟨L,le,run⟩ := steps r β q H hr hu hlo hhi hq hH hβ L₀ hl
  refine ⟨L,le,?_⟩
  intro I₀ hI
  obtain ⟨I,ge,run⟩ := run I₀ hI
  refine ⟨I,ge,?_⟩
  intro C hc
  obtain ⟨b,A,hb,ha,run⟩ := run C hc
  refine ⟨b,A,hb,ha,?_⟩
  intro K₀ hK
  obtain ⟨K,hk,ε,p₀,he,large,hp,scale⟩ := run K₀ hK
  refine ⟨K,hk,1,p₀,1+ε,large,hp,?_⟩
  intro n
  obtain ⟨N,hn,table⟩ := scale n
  have clk := mesh_clock (hI.trans ge) N (show 1 ≤ N by omega)
  exact ⟨N,hn,fun ξ r hξ hr => physical_scale ad clk.1 clk.2.2 (table ξ r hξ hr)⟩

theorem marked_of_tables {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (gain : UnitGain.{0} j.val γ)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y :=
  marked_detection hg witness hr gain fun μ hμ =>
    finite_of_tables ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩ (rows μ hμ)

#print axioms physical_scale
#print axioms finite_of_tables
#print axioms marked_of_tables
end DS5.RealRows
