import Unified.L15Boundary.FreeGap
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Ordered DS5.Gate09
open G23.JointLaw (Space)
open DotCM.Canon
namespace SHEUnified.PairFive.Separate.Canonical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
  Space.m Space.prob Space.complete Space.rc
universe w t
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 650
variable {k β L b c C h q H K A d p₀ ξ ξ₀ R γ : ℝ}
  {N J j : ℕ} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {hA : 0 < A}
  {μ : State}


/-- The original selectors, mesh, multiplier regularization and ticket.
The only output still needed is the full-line positive physical gap. -/
def PositiveGap (γ β L b c C ξ₀ d A R p₀ q H K : ℝ) (hq : 2 < q) (hk : 0 < K) (hA : 0 < A)
    (μ : State) (N J : ℕ) : Prop :=
  let h := b^N
  ∀ (hh : 0 < h) (_small : h ≤ 1/8) (_mesh : h = s J)
    (V : Space.{0}) (W : WhiteNoise V.P V.ℱ)
    {X : Paths.Process (Sample W pointLaw)} {x : Paths.Field (Sample W pointLaw)}
    (reg : Fixed 2), SchemePath (.white (driver W pointLaw)) reg.scheme γ μ X x →
    Room reg (ξ₀*h^(power 2 γ)) 1 →
    ∀ (wt : Weights (law W pointLaw) (history W pointLaw) X
        (power 2 γ) β L b c C h N hh) (i : labels h),
    let p := selector wt i q H K A hA
    let θ := plusMap W pointLaw p
    let η := minusMap W pointLaw p
    ∀ (δ : Sample W pointLaw → State) (S : Set (Sample W pointLaw)), Measurable[history W pointLaw p.t] δ →
      (∀ᵐ z ∂law W pointLaw, 0 < p.w z → X p.t (θ z) = X p.t z + δ z) →
      (∀ᵐ z ∂law W pointLaw, z ∈ S → z ∈ selected p X θ δ (.white (driver W pointLaw))
        (power 2 γ) d R ∧ θ z ≠ z) →
      Early p S X (futureWhite (driver W pointLaw)) θ η δ (power 2 γ) d p₀ (densityCap R) →
      Nonempty (Absolute.FreeReading (driver W pointLaw) p
        (S.indicator δ) (gapAt S X p.t θ id))

theorem post_of_positive
    (hpos : PositiveGap γ β L b c C ξ₀ d A R p₀ q H K hq hk hA μ N J) :
    Post.{0} γ β L b c C ξ₀ d A R p₀ q H K hq hk hA μ N J := by
  intro hh small mesh V W X x reg sol room wt i p θ η δ S md ord sel early
  let h := b^N
  have f := hpos hh small mesh V W reg sol room wt i δ S md ord sel early
  have start : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr
    (by linarith [p.tx.1])
  obtain ⟨hb,_,endTime⟩ := DotCM.Mix.physical_bounds (p.t-h.toNNReal)
    (Real.toNNReal_pos.mpr hh) p.x
  rw [tsub_add_cancel_of_le start] at endTime
  have inv : Absolute.InverseRead (driver W pointLaw) p.t θ η :=
    Absolute.canonical_read W pointLaw (cell W pointLaw p) p.t hb endTime
  exact Absolute.two_sign C hq hk hh hA small mesh md early inv f

end SHEUnified.PairFive.Separate.Canonical
