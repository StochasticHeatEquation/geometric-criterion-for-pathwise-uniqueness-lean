import Unified.Laplace30.SchemeLaw

/-! Translate the original continuous correlation, with its deterministic
heat average, to the two Borel tests on an actual ordered SchemePath.
PairLaw records a deterministic restart under the ordinary noise. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local18 Unified.Local18.Focus
open SHEUnified.Group12
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

universe v
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ : ℝ} {r : Regularization α} {μ ν : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {D : ClockRoot.Driver P F α} {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
  {h : ℝ≥0}

def gapAt (X Y : Paths.Process Ω) (h : ℝ≥0) (ω : Ω) :=
  variationState (X h ω) (Y h ω)

theorem gap_law (hx : SchemePath D r.scheme γ (μ+ν) X u)
    (hy : SchemePath D r.scheme γ μ Y w)
    (ord : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure) :
    HeatLaw P ν (gapAt X Y) := by
  have hz := ordered_heat_law (scheme_heat hx).law (scheme_heat hy).law (by
    rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)
    (fun t _ => ord.mono fun _ ho => ho t)
  have he : variationState (μ+ν) μ = ν := variation_of_sum (by
    rw [FiniteMeasure.toMeasure_add,add_comm])
  rw [he] at hz
  exact hz

/-- The deterministic-start continuous assertion needed from L22. -/
def HeatCorrelation (P : Measure Ω) (ν : State) (X Y : Paths.Process Ω) (h : ℝ≥0) : Prop :=
  ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) →
    ∀ ψ : State → ℝ, Continuous ψ → (∀ η, 0 ≤ ψ η) →
    (∃ B, ∀ η, ψ η ≤ B) → downTest ψ →
    (∫ ω, obs g (gapAt X Y h ω) * ψ (Y h ω) ∂P) ≤
      (∫ x, smooth h g x ∂ν.toMeasure) * ∫ ω, ψ (Y h ω) ∂P

theorem continuous_of_heat (hz : HeatLaw P ν (gapAt X Y)) (hh : 0 < h)
    (hc : HeatCorrelation P ν X Y h) :
    ContinuousCorrelation P (gapAt X Y h) (Y h) := by
  intro g ng ψ cψ nψ bψ dψ
  have bg : ∀ x, g x ≤ ‖g‖ := fun x =>
    (Real.norm_of_nonneg (ng x)).symm.le.trans (g.norm_coe_le_norm x)
  have he := (borel_mean hz hh g.continuous.measurable ng bg).2
  have hr := hc g ng ψ cψ nψ bψ dψ
  simp_rw [smooth_original] at hr
  exact (le_of_le_of_eq hr (congrArg (fun z => z * ∫ ω, ψ (Y h ω) ∂P) he.symm))

theorem actual_double_borel (hx : SchemePath D r.scheme γ (μ+ν) X u)
    (hy : SchemePath D r.scheme γ μ Y w)
    (ord : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    (hh : 0 < h) (hc : HeatCorrelation P ν X Y h)
    {g : ℝ → ℝ} {L : ℝ} (hg : Test g L)
    {ψ : State → ℝ} {B : ℝ} (mp : Measurable ψ) (np : ∀ η, 0 ≤ ψ η)
    (bp : ∀ η, ψ η ≤ B) (dp : downTest ψ) :
    (∫ ω, obs g (gapAt X Y h ω) * ψ (Y h ω) ∂P) ≤
      (∫ x, smooth h g x ∂ν.toMeasure) * ∫ ω, ψ (Y h ω) ∂P := by
  have hz := gap_law hx hy ord
  have hs := both_borel (hz h hh).1 ((scheme_heat hy).law h hh).1
    (fun _ _ tf => (borel_mean hz hh tf.measurable tf.nonneg tf.bound).1)
    (continuous_of_heat hz hh hc) hg mp np bp dp
  have he := (borel_mean hz hh hg.measurable hg.nonneg hg.bound).2
  simp_rw [smooth_original]
  exact hs.trans_eq (congrArg (fun z => z * ∫ ω, ψ (Y h ω) ∂P) he)

/-- No conditioning or tilt is part of the restarted law. -/
def PairLaw (r : Regularization α) (γ : ℝ) (h : ℝ≥0) (μ ν : State)
    (J : Measure (State × State)) : Prop :=
  ∃ (Λ : Type v) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
    (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ))
    (_ : G.IsComplete R) (_ : G.IsRightContinuous) (L : ClockRoot.Driver R G α)
    (U V : Paths.Process Λ) (a b : Paths.Field Λ),
    SchemePath L r.scheme γ (μ+ν) U a ∧ SchemePath L r.scheme γ μ V b ∧
    (∀ᵐ ω ∂R, ∀ t, (V t ω).toMeasure ≤ (U t ω).toMeasure) ∧
    HeatCorrelation R ν U V h ∧ J = R.map (atPair U V h)

/-- The continuous L22 statement is needed only for the very same
deterministic-start family that realizes the restart. -/
def PairContinuous (R : Measure Ω) (U : State → Paths.Process Ω) (h : ℝ≥0) : Prop :=
  ∀ μ ν : State, HeatCorrelation R ν (U (μ+ν)) (U μ) h

def OrdinaryTail (r : Regularization α) (γ : ℝ) (h : ℝ≥0) (y k c₀ C c : ℝ) : Prop :=
  ∀ (Λ : Type v) [m : MeasurableSpace Λ] (R : Measure Λ) [IsProbabilityMeasure R]
    (G : Filtration ℝ≥0 m) [G.IsComplete R] [G.IsRightContinuous]
    (L : ClockRoot.Driver R G α) (μ : State) (V : Paths.Process Λ) (b : Paths.Field Λ),
    SchemePath L r.scheme γ μ V b →
    R.real {ω | obs (intervalTest y h k) (V h ω) < c₀ * heatLevel y h k μ} ≤
      C * exp (-c * (heatLevel y h k μ)^(1-γ))

def pairMean (J : Measure (State × State)) (f : ℝ → ℝ) :=
  ∫ z, payoff f z.2 ∂J

theorem pairMean_map {U V : Paths.Process Ω} (mu : Measurable (U h))
    (mv : Measurable (V h)) {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (P : Measure Ω) :
    pairMean (P.map (atPair U V h)) f = ∫ η, payoff f η ∂P.map (V h) := by
  have mp : Measurable (payoff f) := hf.obs_meas.neg.exp
  have mz : Measurable (atPair U V h) := mu.prodMk mv
  unfold pairMean
  rw [integral_map mz.aemeasurable (show Measurable (fun z : State × State => payoff f z.2) from mp.comp measurable_snd).aestronglyMeasurable,
    integral_map mv.aemeasurable mp.aestronglyMeasurable] <;> rfl

theorem fiber_cost_le {d : ℝ} (hd : 0 < d) (hh : 0 < h)
    {f : ℝ → ℝ} {M : ℝ} (hf : Test f M)
    {J : Measure (State × State)} (hj : PairLaw.{v} r γ h μ ν J) :
    (∫ z, pairingCost d f z ∂J) ≤ mass ν / d * pairMean J f := by
  obtain ⟨Λ,mΛ,R,iR,G,iG,jG,L,U,V,a,b,hU,hV,ord,hc,hJ⟩ := hj
  letI := mΛ
  letI := iR
  letI := iG
  letI := jG
  let Q : Terminal := fun _ => R.map (V h)
  have hu := (scheme_heat hU).law
  have hv := (scheme_heat hV).law
  have hs := continuous_of_heat (gap_law hU hV ord) hh hc
  have hcost := ordered_pair_cost (Q := Q) (J := fun _ _ => J) hu hv
    (fun t _ => ord.mono fun _ ho => ho t) hh hs rfl hJ hf
  have he : pairMean J f = value Q f μ := by
    rw [hJ]
    exact pairMean_map (hu h hh).1 (hv h hh).1 hf R
  rw [he]
  unfold pairingCost
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hcost hd.le

theorem fiber_tail (hh : 0 < h) {y k c₀ C c : ℝ}
    (ht : OrdinaryTail.{v} r γ h y k c₀ C c)
    {J : Measure (State × State)} (hj : PairLaw.{v} r γ h μ ν J) :
    ∃ Q : Terminal, IsProbabilityMeasure (Q μ) ∧
      (Q μ).real {η | obs (intervalTest y h k) η < c₀ * heatLevel y h k μ} ≤
        C * exp (-c * (heatLevel y h k μ)^(1-γ)) ∧
      pairMean J (intervalTest y h k) = value Q (intervalTest y h k) μ := by
  obtain ⟨Λ,mΛ,R,iR,G,iG,jG,L,U,V,a,b,hU,hV,ord,_,hJ⟩ := hj
  letI := mΛ
  letI := iR
  letI := iG
  letI := jG
  have hf := interval_test (y := y) (k := k) (NNReal.coe_pos.mpr hh)
  have hv := ((scheme_heat hV).law h hh).1
  refine ⟨fun _ => R.map (V h),
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr iR,?_,?_⟩
  · rw [measureReal_def,Measure.map_apply hv (measurableSet_lt hf.obs_meas measurable_const)]
    exact ht Λ R G L μ V b hV
  · rw [hJ]
    exact pairMean_map ((scheme_heat hU).law h hh).1 hv hf R

end Unified.Laplace30
