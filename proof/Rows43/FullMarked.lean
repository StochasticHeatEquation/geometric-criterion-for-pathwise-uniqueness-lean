import Rows43.Positive
import L43L17.Audit25

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 900
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected seed ratio25_multiplier ratio25_nonneg)
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
open Unified.Local16
open Unified.Theory10 Unified.Theory10.Window Unified.DotTakeover.L44
open SHEUnified.PairFive.Separate.Absolute (graph)
open DS5.RealRows.Sign.Elapsed (atCut future)
open SHEUnified.R2
open Unified.Stable (MarkedPRM)
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open DS5.RealRows.Same43 (actualGap post_predictable multiplier change ratio_root gap_mass restart_order)
variable {j : Stable.Index} {γ C p₀ H a A K q k b ε : ℝ} {he : 0 < ε} {J : ℕ}
    {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State} {reg : Fixed j.val}
    {base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)}
    {δ : Sample j → State} {S : Set (Sample j)}
variable {β L d : ℝ} {N : ℕ} {hA : 0 ≤ A}


/-- Uniform physical scale with R25's original choice of parameters and both signs. -/
theorem physical_marked43 (j : Stable.Index) (μ : State) (hL : 0 < L)
    (hγ : 1/(j.val:ℝ) ≤ γ) (hγ' : γ < 1) {I : ℕ} (hi : 3 ≤ I) (hc : 0 < C) :
    ∃ ε b A₀ p₀ : ℝ, ∃ _he : 0 < ε, ∃ _h₀ : 0 < A₀, ε < 1 ∧ 0 < b ∧ 0 < p₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ξ R : ℝ, 0 < ξ → 0 < R →
        s (I*N) = (s I)^N ∧ s (I*N) ≤ 1/8 ∧
        ∃ reg : Fixed j.val, Room reg ξ R ∧
        (∃ X u, MarkedPath (driver j) reg.scheme γ μ X u) ∧
        ∀ {q H β K A : ℝ} (hq : 2 < q) (hk : 0 < K) (_cap : A₀ ≤ A),
          MarkedScale.{0} j γ μ q H β K A L (s I) C b p₀ (1+ε) hq hk 1 N (I*N) ξ R := by
  obtain ⟨ε,b,A₀,p₀,he,h₀,hε,hb,hp,front⟩ := physical_marked j μ hL hγ hγ' hi hc
  refine ⟨ε,b,A₀,p₀,he,h₀,hε,hb,hp,?_⟩
  intro N hn ξ R hξ hR
  obtain ⟨clk,sm,reg,room,ex,go⟩ := front N hn ξ R hξ hR
  refine ⟨clk,sm,reg,room,ex,?_⟩
  intro q H β K A hq hk cap
  exact go hq hk cap (positive_runs43 j μ γ reg q H β K A L (s I) C b p₀
    he N (I*N) (h₀.le.trans cap) hq hk sm)

end DS5.RealRows.Sign
