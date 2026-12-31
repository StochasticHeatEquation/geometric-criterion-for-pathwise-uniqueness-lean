import Unified.DotTakeover.JointSamplingCommon
import Unified.DotTakeover.OriginalRelativeShort
import Unified.DotTakeover.IndicatorShortCommon
import Unified.Local16.StrongOrderActual

/-! One actual common-grid schedule, before selecting the physical pairs.
The exact upstream R14 universal threshold lemma used by R16, not the
existential export, permits all other cofinal selection requirements. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.JointSampling
open Unified.Laplace30
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel ordinary_realized_kernel innerTest)
open Unified.DotTakeover.IndicatorShort
open Unified.Local16.Window05 (massPower)
open SHEG14.FirstHit (PaperGrid samplingUnit_pos samplingUnit_le_one samplingDelta_pos samplingTau_pos samplingCount_mul_le)
universe w
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 2000000

/-- One fixed short-Laplace constant independent of D0,b,R and mass cutoffs. -/
def FixedCommonThresholds {α γ : ℝ} (adm : RootAux.Admissible α γ) (C : ℝ) : Prop :=
    ∀ (D0 : ℝ≥0), 4≤D0 → ∀ (b R : ℝ), 0<b → 8≤R →
    ∀ (d : ℕ→ℝ), (∀ n, 0<d n) →
    ∃ e ξ M : ℕ→ℝ,
      (∀ n, 0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n/d n) atTop (𝓝 0) ∧
      (∀ n, 0<ξ n ∧ 0<M n) ∧
      ∀ B : ℕ→Strong.Fixed α,
        (∀ᶠ n in atTop, ShortTransfer.atThreshold (B n) (ξ n) (M n)) →
        ∀ i, ∀ᶠ n in atTop, LiteralGridRate.{w} adm (B n) D0 b R C (e n) i 
theorem physical_uniform_thresholds {α γ : ℝ} (adm : RootAux.Admissible α γ) :
    ∃ C : ℝ, 1≤C ∧ FixedCommonThresholds.{w} adm C := by
  obtain ⟨C,hC,H⟩ := ShortTransfer.r3_common_grid.{w} ⟨adm.lower,adm.upper⟩
    ⟨adm.power,adm.sub⟩ (ShortTransfer.stable_near_actual.{w} α γ)
  refine ⟨C,hC,?_⟩
  intro D0 hD0 b R hb hR d hd
  let g := fun i => PaperGrid.mk 0 i D0 b
  let J := fun i => (g i).J (massPower α γ)
  let Δ := fun i => (g i).Δ (massPower α γ)
  let τ := fun i => (g i).τ
  have hq : ∀ i, 0<(g i).q := fun i => samplingUnit_pos i hD0
  have hq1 : ∀ i, (g i).q≤1 := fun i => samplingUnit_le_one i hD0
  have hΔ : ∀ i, 0<Δ i := fun i => samplingDelta_pos (hq i) b _
  have hτ : ∀ i, 0<τ i := fun i => samplingTau_pos (hq i)
  have hJ : ∀ i, (J i:ℝ≥0)*Δ i≤τ i := fun i => samplingCount_mul_le (hq i) b _
  obtain ⟨e,ξ,M,he,he0,hed,hpos,H⟩ := H J Δ τ hΔ hτ hJ
    (fun i => ((g i).q:ℝ)) (fun _ => b) (fun _ => R) d hd
  refine ⟨e,ξ,M,he,he0,hed,hpos,?_⟩
  intro B hB i
  filter_upwards [H B hB i] with n hn
  intro Ω m P ip F iF jF L gg Q
  obtain ⟨h1,h2⟩ := hn Ω P F L Q (ordinary_realized_kernel adm L (B n))
  have hu : 0<((g i).q:ℝ) := NNReal.coe_pos.mpr (hq i)
  have hu1 : ((g i).q:ℝ)≤1 := by exact_mod_cast hq1 i
  constructor
  · intro x hx j hj hj'
    have hcommon : UniformContinuousShort (Q ((j:ℝ≥0)*Δ i))
        (Metric.closedBall (0:ℝ) (2+3/4*R*Real.sqrt ((g i).q:ℝ)))
        ((((g i).q:ℝ)^b)^2)⁻¹ ((j:ℝ)*(Δ i:ℝ)) (massPower α γ) C (e n) := h1 j hj hj'
    have hint := (both_uniform_tests_of_common hu hu1 hb.le (by linarith : 0≤R) hx hcommon).1
    have hs := actual_inner_short_of_uniform_continuous adm L (B n)
      ((j:ℝ≥0)*Δ i) x R hu (by simpa only [NNReal.coe_mul,NNReal.coe_natCast] using hint)
    intro μ ν
    exact ⟨ordinary_delta_nonneg adm L (B n) _ (inner_test hu x R) μ ν,
      by simpa only [NNReal.coe_mul,NNReal.coe_natCast] using hs μ ν⟩
  · intro t x hx gp j
    have hcommon : UniformContinuousShort (Q (gp.T-gp.v (massPower α γ) j))
        (Metric.closedBall (0:ℝ) (2+3/4*R*Real.sqrt ((g i).q:ℝ)))
        ((((g i).q:ℝ)^b)^2)⁻¹
        ((gp.T-gp.v (massPower α γ) j:ℝ≥0):ℝ) (massPower α γ) C (e n) :=
      h2 gp.s1 gp.q j
    have hout := (both_uniform_tests_of_common hu hu1 hb.le (by linarith : 0≤R) hx hcommon).2
    have hs := actual_outer_short_of_uniform_continuous adm L (B n)
      (gp.T-gp.v (massPower α γ) j) x R hout
    intro μ ν
    exact ⟨ordinary_delta_nonneg adm L (B n) _ (Unified.Hit27.test_ok hu x R b) μ ν,hs μ ν⟩


end Unified.DotTakeover.JointSampling
#print axioms Unified.DotTakeover.JointSampling.physical_uniform_thresholds
