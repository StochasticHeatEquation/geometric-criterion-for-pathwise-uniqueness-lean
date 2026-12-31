import KilledInitial45
import KilledPlan45
import KilledSupport45

/-! Public integration points for the two original drivers. The
initial and clock moments are used only for the extra mass results. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory11.BandClosure
open Unified.Theory07

theorem stable_from_initial45 (D : MarkedPRM a P F) (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) (hc : Multiplier F U c L)
    (hp : Plan G r T) (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y)
    (pos : NeedsPositive D T U c L ν (noneInserted F))
    (small : ∀ z ∈ r, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (later z.cut c)) :
    ∃ u v X Y, StableEvolution D none T c v ν .empty Y ∧
      Run D G r T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        ∃ A J, Checked45 P F (stable45 D) G r T c u ξ X A ∧
          Domination45 P F (stable45 D) T c v ν X Y J) := by
  obtain ⟨u,v,X,Y,hv,g,h⟩ :=
    Theory11.Restart43.expanded_from_bands D hu hb hc hp hx hy h0 hs hn pos small
  exact ⟨u,v,X,Y,hv,g,fun hi hr => g.below45 (h hi hr) hv hr⟩

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem Checked45.all_earlier {J : ℝ≥0 → Ω → ℝ} (g : Checked45 P F R G r T c u ξ X A)
    (h : Domination45 P F R T c v ν X Y J) (t : ℝ≥0) (ht : t ≤ T) :
    (P[regular45 X T t | F 0] =ᵐ[P] fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure) ∧
    ∃ I, At45 P F R G T c u ξ X A t I ∧
      ∀ᵐ ω ∂P, plus45 ξ (A.weight t) I t ω = regular45 X T t ω ∧
        ∀ s ≤ t, 0 ≤ plus45 ξ (A.weight t) I s ω ∧
          plus45 ξ (A.weight t) I s ω ≤ regular45 X T s ω ∧
          regular45 X T s ω ≤ freePath45 ν J s ω := by
  obtain ⟨I,hI⟩ := g.terminal t ht
  exact ⟨g.survival ht,I,hI,h.compare ht hI⟩

end Unified.DotTakeover.L44
