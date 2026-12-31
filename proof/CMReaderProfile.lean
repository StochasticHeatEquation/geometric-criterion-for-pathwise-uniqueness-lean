import CMReaderEstimates
import CMProfileProb

/-! Connect deterministic weights and pointwise conditional short
backward heat estimates to the actual canonical reader. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}


theorem profile_threshold {b k C q K r ε : ℝ} (he : 0 < ε) (hq : 0 < q) :
    ∃ A : ℝ, 1 ≤ A ∧ profileBudget b k C q K r / A^q ≤ ε := by
  let d := max 1 (profileBudget b k C q K r / ε)
  have hd : 1 ≤ d := le_max_left _ _
  have h0 := zero_lt_one.trans_le hd
  refine ⟨d ^ q⁻¹,Real.one_le_rpow hd (by positivity),?_⟩
  rw [Real.rpow_inv_rpow h0.le hq.ne',div_le_iff₀' h0]
  exact (div_le_iff₀ he).mp (le_max_right _ _)

theorem reader_profile
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} {w : WhiteData → ℝ}
    (mw : Measurable[arrayPast W s] w)
    {x k C q A D b θ : ℝ} {N : ℕ} (eq : (h:ℝ) = b^N)
    (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k) (hc : 0 ≤ C) (ha : 0 < A) (hq : 0 < q)
    (ht : 0 ≤ θ) (ht' : θ < 1) (hd : 0 ≤ D)
    (start : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
       gridStart x k b C N (atState r μ s (whiteRecord W ω)))
    (hm : ∀ i ≤ N,
      let g := fun ω => lossAt x k b q N i (atState r μ s (whiteRecord W ω))
        (atState r μ (s+h) (whiteRecord W ω))
      Integrable g P ∧ ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) → P[g | F s] ω ≤ D*θ^i) :
    ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      P[ticket W (atState r μ (s+h) ⁻¹' profile h x k A)ᶜ | F s] ω ≤
        profileBudget b k C q D θ / A^q := by
  have me : MeasurableSet[F s] {ω | 0 < w (whiteRecord W ω)} :=
    measurableSet_lt measurable_const (mw.comp (array_known W s))
  have my := ((state_known W hξ hγ hr μ (s+h)).mono (arrayPast_le W _) le_rfl).comp
    (white_meas W)
  rw [eq]
  exact profile_probability hb hb' hk hc ha hq ht ht' hd me (atState r μ s ∘ whiteRecord W)
    _ my start hm

end DotCM.Mix
#check @DotCM.Mix.profile_threshold
#print axioms DotCM.Mix.profile_threshold
#check @DotCM.Mix.reader_profile
#print axioms DotCM.Mix.reader_profile
