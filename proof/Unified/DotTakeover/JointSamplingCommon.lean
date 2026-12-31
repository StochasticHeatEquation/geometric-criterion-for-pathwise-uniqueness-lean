import Unified.Laplace30.ShortLaplaceProof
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

/-- Exact order for the two deterministic starts on the same actual
ordinary terminal reader, not a separate comparison hypothesis. -/
theorem ordinary_delta_nonneg {α γ : ℝ} {Ω : Type w} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] (adm : RootAux.Admissible α γ)
    (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) (t : ℝ≥0)
    {f : ℝ→ℝ} {A : ℝ} (hf : Test f A) (μ ν : State) :
    0 ≤ delta (ordinaryRealizedKernel adm L B t) f μ ν := by
  obtain ⟨Y,y,hY,hKY⟩ := ordinary_realized_kernel adm L B μ
  obtain ⟨X,x,hX,hKX⟩ := ordinary_realized_kernel adm L B (μ+ν)
  have hle : μ.toMeasure ≤ (μ+ν).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  have ho := Strong.pathwise_order hY hX hle
  have hYm : Measurable (Y t) := (Strong.path_equation hY).2.1.adapted.measurable
  have hXm : Measurable (X t) := (Strong.path_equation hX).2.1.adapted.measurable
  have hpay : StronglyMeasurable (payoff f) := hf.obs_meas.neg.exp.stronglyMeasurable
  unfold delta value
  rw [← hKY t,← hKX t, integral_map_of_stronglyMeasurable hYm hpay,
    integral_map_of_stronglyMeasurable hXm hpay]
  apply sub_nonneg.mpr
  apply integral_mono_ae (Unified.Hit27.payoff_integrable hXm hf) (Unified.Hit27.payoff_integrable hYm hf)
  filter_upwards [ho] with ω hω
  exact Real.exp_le_exp.mpr (neg_le_neg (integral_mono_measure (hω t)
    (ae_of_all _ hf.nonneg) (hf.int (X t ω))))

theorem inner_test {u b : ℝ} (hu : 0<u) (x R : ℝ) :
    Test (innerTest x R u b) ((u^b)⁻¹) := by
  have hA : 0≤(u^b)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hu.le _)
  unfold innerTest
  refine ⟨measurable_const.indicator measurableSet_ball, ?_,?_⟩
  · intro z
    exact indicator_nonneg (fun _ _ => hA) z
  intro z
  by_cases hz : z ∈ Metric.ball x (R*Real.sqrt u/4)
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    exact hA

/-- Both exact original indicator families on an actual single
regularization coefficient and the actual reader. -/
def LiteralGridRate {α γ : ℝ} (adm : RootAux.Admissible α γ)
    (B : Strong.Fixed α) (D0 : ℝ≥0) (b R C e : ℝ) (i : ℕ) : Prop :=
  ∀ (Ω : Type w) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (L : ClockRoot.Driver P F α),
    let g := PaperGrid.mk 0 i D0 b
    let Q := ordinaryRealizedKernel adm L B
    (∀ x : ℝ, |x|≤2 → ∀ j : ℕ, 0<j → j≤g.J (massPower α γ) →
      OriginalRelativeShort (Q ((j:ℝ≥0)*g.Δ (massPower α γ))) (innerTest x R g.q b)
        ((j:ℝ)*(g.Δ (massPower α γ):ℝ)) (massPower α γ) C e) ∧
    (∀ t : ℝ≥0, ∀ x : ℝ, |x|≤2 →
      let gp := PaperGrid.mk t i D0 b
      ∀ j : Fin (gp.J (massPower α γ)),
        OriginalRelativeShort (Q (gp.T-gp.v (massPower α γ) j))
          (Unified.Hit27.test x R gp.q b) ((gp.T-gp.v (massPower α γ) j:ℝ≥0):ℝ)
          (massPower α γ) C e)

/-- One deterministic epsilon/offset/active-radius schedule, universal
over every sequence of actual regularizations tighter than it. The
mass denominator may be any strictly positive lower cutoff. This is
the exact physical (not arbitrary abstract) fixed-grid reader of R16,
with both Borel indicator tests and the true order lower bound. -/
theorem physical_common_thresholds {α γ : ℝ} (adm : RootAux.Admissible α γ)
    (D0 : ℝ≥0) (hD0 : 4≤D0) {b R : ℝ} (hb : 0<b) (hR : 8≤R)
    (d : ℕ→ℝ) (hd : ∀ n, 0<d n) :
    ∃ C : ℝ, 1≤C ∧ ∃ e ξ M : ℕ→ℝ,
      (∀ n, 0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n/d n) atTop (𝓝 0) ∧
      (∀ n, 0<ξ n ∧ 0<M n) ∧
      ∀ B : ℕ→Strong.Fixed α,
        (∀ᶠ n in atTop, ShortTransfer.atThreshold (B n) (ξ n) (M n)) →
        ∀ i, ∀ᶠ n in atTop, LiteralGridRate.{w} adm (B n) D0 b R C (e n) i := by
  let g := fun i => PaperGrid.mk 0 i D0 b
  let J := fun i => (g i).J (massPower α γ)
  let Δ := fun i => (g i).Δ (massPower α γ)
  let τ := fun i => (g i).τ
  have hq : ∀ i, 0<(g i).q := fun i => samplingUnit_pos i hD0
  have hq1 : ∀ i, (g i).q≤1 := fun i => samplingUnit_le_one i hD0
  have hΔ : ∀ i, 0<Δ i := fun i => samplingDelta_pos (hq i) b _
  have hτ : ∀ i, 0<τ i := fun i => samplingTau_pos (hq i)
  have hJ : ∀ i, (J i:ℝ≥0)*Δ i≤τ i := fun i => samplingCount_mul_le (hq i) b _
  obtain ⟨C,hC,H⟩ := ShortTransfer.r3_common_grid.{w} ⟨adm.lower,adm.upper⟩
    ⟨adm.power,adm.sub⟩ (ShortTransfer.stable_near_actual.{w} α γ)
  obtain ⟨e,ξ,M,he,he0,hed,hpos,H⟩ := H J Δ τ hΔ hτ hJ
    (fun i => ((g i).q:ℝ)) (fun _ => b) (fun _ => R) d hd
  refine ⟨C,hC,e,ξ,M,he,he0,hed,hpos,?_⟩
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

/-- Every positive lower mass cutoff is enough for the same relative
error after selecting a physical pair with larger actual mass. -/
theorem relative_error_of_lower {d m e : ℕ→ℝ}
    (hd : ∀ n, 0<d n) (he : ∀ n, 0≤e n) (hm : ∀ n, d n≤m n)
    (h : Tendsto (fun n=>e n/d n) atTop (𝓝 0)) :
    Tendsto (fun n=>e n/m n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => div_nonneg (he n) ((hd n).le.trans (hm n)))
    (fun n => div_le_div_of_nonneg_left (he n) (hd n) (hm n))

/-- Intersect any cofinal physical family with a prescribed stage offset
and active-interval threshold. It remains cofinal; no independent
choice of a second physical solution is made. -/
theorem restrict_cofinal {α : ℝ} {Ω : Type*} (B : Ω→Strong.Fixed α)
    (rich : ∀ δ R : ℝ, 0<δ → 0<R →
      ∃ a : Ω, ShortTransfer.atThreshold (B a) δ R)
    {ξ M : ℝ} (hξ : 0<ξ) (hM : 0<M) :
    ∀ δ R : ℝ, 0<δ → 0<R →
      ∃ a : {a : Ω // ShortTransfer.atThreshold (B a) ξ M},
        ShortTransfer.atThreshold (B a.val) δ R := by
  intro δ R hδ hR
  obtain ⟨a,ha⟩ := rich (min ξ δ) (max M R) (lt_min hξ hδ)
    (hM.trans_le (le_max_left _ _))
  have h1 : ShortTransfer.atThreshold (B a) ξ M :=
    ⟨ha.1.trans (min_le_left _ _),(Icc_subset_Icc
      (neg_le_neg (le_max_left M R)) (le_max_left M R)).trans ha.2⟩
  exact ⟨⟨a,h1⟩,ha.1.trans (min_le_right _ _),(Icc_subset_Icc
    (neg_le_neg (le_max_right M R)) (le_max_right M R)).trans ha.2⟩

end Unified.DotTakeover.JointSampling
#print axioms Unified.DotTakeover.JointSampling.ordinary_delta_nonneg
#print axioms Unified.DotTakeover.JointSampling.physical_common_thresholds
#print axioms Unified.DotTakeover.JointSampling.relative_error_of_lower
#print axioms Unified.DotTakeover.JointSampling.restrict_cofinal

