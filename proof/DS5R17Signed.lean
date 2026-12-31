import STV8Site
import DS5R16Family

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
open DS5.Config (driver probLaw Sample)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {ε : ℝ} {he : 0 < ε}

/-- Single-site positive-side input. The two driver tests are evaluated
    on the stopped paths from this positive side and its actual inverse. -/
def MarkEntry (X : Paths.Process (Sample j)) {x : Paths.Field (Sample j)}
    {reg : Fixed j.val} (sol : MarkedPath (driver j) reg.scheme γ μ X x)
    (H k b p₀ C : ℝ) (hq : 2 < q) (hk : 0 < K) (hA : 0 ≤ A) (he : 0 < ε)
    (v : Label (s J) → Sample j → ℝ) (i : labels (s J)) : Prop :=
  ∃ (p : Origin (Sample j) K q J) (z : Sign.Positive X p he (k+1/2) A k b p₀),
    (p.t:ℝ) = i.val.1 ∧ p.x = i.val.2 ∧ z.w =ᵐ[probLaw j] byLabel (s_pos J) v i ∧
    ∀ σ c V (me : MeasurableSet ((z.stop sol hA H σ).trial.success c V)),
      FarPair.OnStable ((z.stop sol hA H σ).trial.label C hq hk (s_pos J) me) (driver j)

theorem marked_assemble {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {reg : Fixed j.val} (sol : MarkedPath (driver j) reg.scheme γ μ X x)
    {v : Label (s J) → Sample j → ℝ} (hA : 0 ≤ A)
    (site : ∀ i, MarkEntry X sol H k b p₀ C hq hk hA he v i) :
    ∃ g : Family j q H (k+1/2) K A J v hq hk C ε he, g.actual.linked X k b p₀ := by
  unfold MarkEntry at site
  choose p z t y w test using site
  exact ⟨Sign.family p z sol hA t y w (fun σ i => test i σ),
    Sign.linked (H:=H) (hq:=hq) (hk:=hk) (C:=C) p z sol hA t y w (fun σ i => test i σ)⟩

def MarkTable (j : Stable.Index) (γ : ℝ) (μ : State)
    (q H β K A L B C b p₀ ε : ℝ) (hq : 2 < q) (hk : 0 < K) (ha : 0 ≤ A) (he : 0 < ε)
    (N J : ℕ) (ξ r : ℝ) : Prop :=
  let k := growthHeightExponent j.val γ
  ∃ reg : Fixed j.val, Room reg ξ r ∧
    ∀ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j))
      (sol : MarkedPath (driver j) reg.scheme γ μ X x)
      (v : Label (s J) → Sample j → ℝ),
      Eligible (DS5.Config.F j) X v k β L B C N →
        ∀ i, MarkEntry X sol H k b p₀ C hq hk ha he v i

theorem marked_table {ξ r : ℝ} (clk : B^N = s J) (ha : 0 ≤ A)
    (one : MarkTable j γ μ q H β K A L B C b p₀ ε hq hk ha he N J ξ r) :
    PhysicalTable j γ μ q H β K A L B C b p₀ ε hq hk he N J ξ r := by
  obtain ⟨reg,room,make⟩ := one
  refine ⟨reg,room,?_⟩
  intro X x sol
  rw [clk]
  intro v e
  obtain ⟨g,hg⟩ := marked_assemble sol ha (make X x sol v e)
  exact ⟨s_pos J,g.actual,hg⟩

def MarkSites (j : Stable.Index) (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent j.val γ
  let a := k+1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
      ∀ L₀ : ℝ, 0 < L₀ → ∃ L ≥ L₀, ∀ I₀ : ℕ, 3 ≤ I₀ → ∃ I ≥ I₀,
      ∀ C : ℝ, 0 < C → ∃ b A : ℝ, 0 < b ∧ ∃ ha : 0 < A, ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ (K : ℝ) (hk : 0 < K) (ε p₀ : ℝ) (he : 0 < ε), K₀ ≤ K ∧ 0 < p₀ ∧
        ∀ n : ℕ, ∃ N ≥ n+1, ∀ ξ r : ℝ, 0 < ξ → 0 < r →
          MarkTable j γ μ q H β K A L (s I) C b p₀ ε hq hk ha.le he N (I*N) ξ r

theorem tables_of_sites (steps : MarkSites j γ ρ μ) : Tables j γ ρ μ := by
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
  refine ⟨K,hk,ε,p₀,he,large,hp,?_⟩
  intro n
  obtain ⟨N,hn,table⟩ := scale n
  have clk := mesh_clock (hI.trans ge) N (show 1 ≤ N by omega)
  exact ⟨N,hn,fun ξ r hξ hr => marked_table clk.2.1 ha.le (table ξ r hξ hr)⟩

end DS5.RealRows
