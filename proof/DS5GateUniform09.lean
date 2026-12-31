import DS5GateEvent09

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed State)
open Unified.Local17.Physical (powerIndex focus)
open Unified.DotTakeover.Zoom (flag supProfile initial initial_meas adapted
  final_interval_profile profile_threshold short_actual box_iff exceeds profile)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Gate09
set_option maxHeartbeats 2000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Q H a K A h α γ q b C L d R e T : ℝ}
    {p : Trial P F Q H a K A h} {X : Paths.Process Ω} {N : ℕ}

/-- Parameters q and Q play different roles. q is the source exponent
    between αγ and α. Q is the spatial tube exponent of the trial.
    The lower probability is chosen before N, the weight, the label,
    the regularization, the driver, and the two physical paths. -/
theorem uniform {c M : ℝ} (ad : RootAux.Admissible α γ) (hj : α*γ < q)
    (hq : q < α) (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) (hm : 0 < c) (hm' : 0 ≤ M) :
    ∃ d A₀ K₀ p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A L : ℝ} (p : Trial P F Q H (powerIndex α γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}
      {D : ClockRoot.Driver P F α} {reg : Fixed α} {θ : Ω → Ω} {Δ : Ω → State},
      A₀ ≤ A →
      SchemePath D reg.scheme γ μ X v →
      Screen p X (powerIndex α γ) L b C N →
      Statistics p Δ q c M →
      (∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) →
      (Snapshot p Δ → Ticket p X θ Δ D (powerIndex α γ) d K₀ p₀) ∧
      ((∀ᵐ z ∂P, z ∈ selected p X θ Δ D (powerIndex α γ) d K₀ → θ z ≠ z → z ∈ p.cut) →
        ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w) := by
  have ha := zero_lt_one.trans ad.lower
  have j : 1 ≤ α*γ := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp ad.power
  have hq' := j.trans_lt hj
  obtain ⟨d,R,e,lim⟩ := limits hq' hm hm' (show 0 ≤ M+1 by positivity)
  have pos := div_pos lim.low lim.high
  obtain ⟨T,_,last⟩ := choose_last.{u} ad hj hq hb hb' hc pos
  refine ⟨d,cap09 d R e T,Real.sqrt (R/e),(d/R)/2, lim.low,
    lim.high.trans_le (le_max_left _ _), Real.sqrt_pos.2 (div_pos lim.high lim.slope),
    half_pos pos,?_⟩
  intro n hn h hh Ω m P pr F rc fc Q H K A L p μ X v D reg θ Δ cap sol screen stat ord
  exact ⟨make_ticket hq' hb hb' hn hh lim cap last sol screen stat ord,
    start hq' hb hb' hn hh lim cap last sol screen stat ord⟩

#check @uniform
#print axioms uniform
end DS5.Gate09
