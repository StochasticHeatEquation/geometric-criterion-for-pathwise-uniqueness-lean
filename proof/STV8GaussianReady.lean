import STV8PositiveGap
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open Unified.Theory07.Killing (s)
open SHEUnified.PairFive.Separate (UniformWeights power)
open SHEUnified.PairFive.Separate.Canonical (PositiveGap Gate)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Front
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
theorem gaussian_ready (γ ρ : ℝ) :
  ∀ (μ : State), μ ≠ 0 → ∀ {r β H q : ℝ}
    (_ : SHEUnified.PairFive.Separate.Schedule (power 2 γ) ρ r β H q)
    {L c C ξ₀ d A R p₀ K : ℝ} {I : ℕ},
      0 < L → 3 ≤ I → 0 < c → 0 < C →
      UniformWeights.{0} 2 γ β L (s I) c C μ →
      0 < ξ₀ → 0 < d → 0 < R → 0 < p₀ →
      Gate γ L (s I) C ξ₀ d A R p₀ →
      ∀ (hq : 2 < q) (hk : 0 < K) (ha : 0 < A),
        1 ≤ K → ∀ N : ℕ, 1 ≤ N →
        PositiveGap γ β L (s I) c C ξ₀ d A R p₀ q H K hq hk ha μ N (I*N) := by
  intro μ hm r β H q schedule L c C ξ₀ d A R p₀ K I hl hi hc hC weight hξ hd hR hp gate hq hk ha hk1 N hn
  exact SHEUnified.PairFive.Separate.Canonical.positive_gap

end DS5.RealRows.Front
#check @DS5.RealRows.Front.gaussian_ready
#print axioms DS5.RealRows.Front.gaussian_ready
