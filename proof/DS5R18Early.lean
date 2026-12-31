import DS5R18Shape
import Unified.L15Boundary.CanonicalFinite
import Unified.L15Boundary.PostGap
import DS5GateCanonical09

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
namespace DS5.RealRows.Front
set_option maxHeartbeats 1600000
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

open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
open SHEUnified.L14Increment (strict_fixed rigidData)
open Unified.Gain37 (Quantitative physical_unit_gain full_small Endpoint)


variable {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ} {τ : ℝ}

open SHEUnified.PairFive.Separate (UniformWeights power)
open SHEUnified.PairFive.Separate.Canonical (PositiveGap Gate WhiteInput Late
  post_of_positive)

theorem gate_actual : WhiteInput γ := by
  intro L q b C hl hg hu hj hq hb hb' hc
  exact DS5.Gate09.canonical_white hl hg hu hj hq hb hb' hc

/-- Fixed, actual initial data, a physical dyadic schedule, and the very weights
    produced by the same spectral witness. No second experiment is stipulated. -/
def GaussianGap (γ ρ : ℝ) : Prop :=
  ∀ (μ : State), μ ≠ 0 → ∀ {r β H q : ℝ}
    (_ : SHEUnified.PairFive.Separate.Schedule (power 2 γ) ρ r β H q)
    {L c C ξ₀ d A R p₀ K : ℝ} {I : ℕ},
      0 < L → 3 ≤ I → 0 < c → 0 < C →
      UniformWeights.{0} 2 γ β L (s I) c C μ →
      0 < ξ₀ → 0 < d → 0 < R → 0 < p₀ →
      Gate γ L (s I) C ξ₀ d A R p₀ →
      ∀ (hq : 2 < q) (hk : 0 < K) (ha : 0 < A),
        1 ≤ K → ∀ N : ℕ, 1 ≤ N →
        PositiveGap γ β L (s I) c C ξ₀ d A R p₀ q H K hq hk ha μ N (I*N)

theorem late_of_gap {ξ₀ d r : ℝ} {I : ℕ} (ha : 0 < A)
    (job : GaussianGap γ ρ) (hm : μ ≠ 0)
    (param : SHEUnified.PairFive.Separate.Schedule (power 2 γ) ρ r β H q)
    (hl : 0 < L) (hi : 3 ≤ I) (hc : 0 < c) (hC : 0 < C)
    (weight : UniformWeights.{0} 2 γ β L (s I) c C μ)
    (hξ : 0 < ξ₀) (hd : 0 < d) (hR : 0 < R) (hp : 0 < p₀)
    (gate : Gate γ L (s I) C ξ₀ d A R p₀) :
    Late.{0} γ β L c C ξ₀ d A R p₀ q H param.qlarge ha μ I := by
  intro K₀ hK
  have hk : 0 < K₀ := zero_lt_one.trans_le hK
  refine ⟨K₀,le_rfl,hk,?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact post_of_positive
    (job μ hm param hl hi hc hC weight hξ hd hR hp gate param.qlarge hk ha hK n hn)

end DS5.RealRows.Front
