import Unified.DotTakeover.Halfline.HalflineRawMean
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace symmDiff
noncomputable section
namespace SHEClosed.Actual.Takeover.Unsmoothed
open SheTheorem Stable Limit Slice PathSpace Driven
attribute [local instance] measure_borel measure_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {δ : Index} {k : ℕ} (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) {a γ : ℝ} (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "v" => rawStage D L μ b hk hg
local notation "X" => rawPath D L μ b hk hg
variable [F.IsComplete P]
theorem raw_adapted (h : Admissible a γ) : Adapted F X := by
  intro t
  by_cases ht : t = 0
  · subst t
    have hz : X 0 = (fun _ : Ω => μ) := by
      funext ω
      exact ite_eq_left rfl
    rw [hz]
    exact measurable_const
  · have ht : 0 < t := bot_lt_iff_ne_bot.mpr ht
    refine @measurable_readings Ω (F t) (X t) fun i => ?_
    let f := Slice.probe i
    let g := endTest true t f
    have hv := raw_pred D L μ b hk hg
    obtain ⟨n,hn⟩ := exists_nat_gt t
    have hw := active_window L b h (end_good true t f) (end_within hn f) hv
    have hp : Measurable[F t] (pre D L b γ v g) := by
      rw [pre_value D L b (end_good true t f) (t:=t) (fun _ hz => indicator_of_notMem hz _) hv]
      exact D.value_adapted hw t
    let Y := fun ω => (∫ x, HeatStart.evolve μ t x * f x) + pre D L b γ v g ω
    have hY : Measurable[F t] Y := measurable_const.add hp
    have he : (fun ω => readings (X t ω) i) =ᵐ[P] Y :=
      (raw_trace D L μ b hk hg).mono fun _ hw => (hw t ht).2 f
    intro U hU
    have hs : (fun ω => readings (X t ω) i) ⁻¹' U =ᵐ[P] Y ⁻¹' U :=
      he.mono fun ω hw => by simp [hw]
    exact ((hY hU).symmDiff (Filtration.IsComplete.measurableSet_of_null
      (measure_symmDiff_eq_zero_iff.mpr hs.symm) t)).congr (symmDiff_symmDiff_cancel_left _ _)

theorem raw_mean_measure (h : Admissible a γ) {t : ℝ≥0} (ht : 0 < t) :
    P.bind (fun ω => (X t ω).toMeasure) = (spread μ (NNReal.coe_pos.mpr ht)).toMeasure :=
  identify_mean ((raw_adapted D L μ b hk hg h t).mono (F.le _) le_rfl)
    (raw_expectation D L μ b hk hg h ht)

#print axioms raw_adapted
#print axioms raw_mean_measure
end SHEClosed.Actual.Takeover.Unsmoothed
