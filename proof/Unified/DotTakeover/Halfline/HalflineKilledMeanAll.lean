import Unified.DotTakeover.Halfline.HalflineKilledTrace
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction symmDiff
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice PathSpace
attribute [local instance] measure_borel measure_countable
variable {H : Set ℝ} {d : ℝ}
theorem killed_end_support_all (t : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    ∀ z : ℝ≥0 × ℝ, z.1 ∉ Ioc 0 t → endKilledTest H d t f z = 0 := by
  intro z hz
  by_cases h0 : 0 < z.1
  · have ht : ¬ z.1 ≤ t := fun h => hz ⟨h0,h⟩
    have h : ¬ 0 < (t:ℝ)-z.1 := not_lt.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_ge ht)))
    simp [endKilledTest,killed_test_nonpos f h]
  · simp [endKilledTest,h0]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)
  (β : FiniteMeasure ℝ) {a γ : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "b" => SHEClosed.Conditional.Scheme.power (α:=a)
local notation "v" => killedStage (H:=H) (d:=d) D L β hk hg
local notation "Y" => killedMeasure (H:=H) (d:=d) D L β hk hg
variable [F.IsComplete P]
theorem killed_expectation_all (side : H = Ioi d ∨ H = Iio d) {σ : FiniteMeasure ℝ}
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    (h : Admissible a γ) {t : ℝ≥0} (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    Integrable (fun ω => ∫ x, f x ∂Y t ω) P ∧
    (∫ ω, ∫ x, f x ∂Y t ω ∂P) = ∫ x, f x ∂killedSpread H d β t := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hv := killed_stage_pred (d:=d) D L β hk hg (open_side side).measurableSet
  have he := (killed_trace D L β hk hg side hb hle).mono fun _ hw => (hw t ht).2 f
  change (fun ω => ∫ x, f x ∂Y t ω) =ᵐ[P] (fun ω => (∫ x, seedK H d β (t,x)*f x) + pre D L b γ v (endKilledTest H d t f) ω) at he
  rw [pre_eq D L b γ (killed_good side t f) (killed_within hn f) hv] at he
  obtain ⟨hi,hz⟩ := simple_mean D
    (active_window L b h (killed_good side t f) (killed_within hn f) hv) n
  refine ⟨((integrable_const _).add hi).congr (EventuallyEq.symm he),?_⟩
  rw [integral_congr_ae (show _ =ᵐ[P] _ from he),MeasureTheory.integral_add
    (integrable_const _) hi,integral_const,probReal_univ,one_smul,hz,add_zero,killedSpread_pair side]

theorem killed_measure_adapted_all (side : H = Ioi d ∨ H = Iio d) {σ : FiniteMeasure ℝ}
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    (h : Admissible a γ) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[F t] (Y t) := by
  refine @measurable_readings Ω (F t) (Y t) fun i => ?_
  let f := Slice.probe i
  let g := endKilledTest H d t f
  have hv := killed_stage_pred (d:=d) D L β hk hg (open_side side).measurableSet
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hw := active_window L b h (killed_good side t f) (killed_within hn f) hv
  have hp : Measurable[F t] (pre D L b γ v g) := by
    rw [pre_value D L b (killed_good side t f) (t:=t) (killed_end_support_all t f) hv]
    exact D.value_adapted hw t
  let Z := fun ω => (∫ x, seedK H d β (t,x)*f x) + pre D L b γ v g ω
  have hZ : Measurable[F t] Z := measurable_const.add hp
  have he : (fun ω => readings (Y t ω) i) =ᵐ[P] Z :=
    (killed_trace D L β hk hg side hb hle).mono fun _ hw => (hw t ht).2 f
  intro U hU
  have hs : (fun ω => readings (Y t ω) i) ⁻¹' U =ᵐ[P] Z ⁻¹' U :=
    he.mono fun ω hw => by simp [hw]
  exact ((hZ hU).symmDiff (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr hs.symm) t)).congr (symmDiff_symmDiff_cancel_left _ _)

theorem killed_mean_measure_all (side : H = Ioi d ∨ H = Iio d) {σ : FiniteMeasure ℝ}
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    (h : Admissible a γ) {t : ℝ≥0} (ht : 0 < t) :
    P.bind (fun ω => (Y t ω).toMeasure) = (killedSpread H d β t).toMeasure :=
  identify_mean ((killed_measure_adapted_all D L β hk hg side hb hle h ht).mono (F.le _) le_rfl)
    (killed_expectation_all D L β hk hg side hb hle h ht)

#print axioms killed_expectation_all
#print axioms killed_measure_adapted_all
#print axioms killed_mean_measure_all
end SHEClosed.Actual.Takeover.Halfline
