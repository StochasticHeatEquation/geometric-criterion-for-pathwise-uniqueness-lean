import SHEUnified.R3.SquarePath
import SHEUnified.R3.SquareLedger
import SHEUnified.R3.SquareCompensation
import SHEUnified.R3.KilledWindows

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0} {U X : ℝ≥0 × Ω → Profile}
    {R : ℝ} {f : Profile}
    [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

theorem square_balance_mean
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (hN : ∀ i ∈ D, Unified.Theory13.HasCompensator P F (dt T) (L.κ.restrict (Ici L.ε)) (N i))
    (C : StoppedChain L T P F N f R τ X U) :
    let A := squareAccount L T (Unified.Theory13.live τ U)
    Integrable (layerReward L N τ U) P ∧ Integrable A P ∧
      (∫ ω, layerReward L N τ U ω ∂P) = ∫ ω, A ω ∂P := by
  let S := preMass L τ U
  let q := Events.threshold L τ U
  let J (i : ℤ) := squarePaid L (N i) S (q i)
  let A (i : ℤ) := squareDue L T S (q i)
  have hr : 0 ≤ R := (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)).trans C.above.le
  obtain ⟨hs,hsb⟩ := square_pre_mass C
  have station (i) (hi : i ∈ D) :
      (∀ ω, Integrable (fun t => squareDebit L S (q i) (t,ω)) (dt T)) ∧
        Integrable (J i) P ∧ Integrable (A i) P ∧
        (∫ ω, J i ω ∂P) = ∫ ω, A i ω ∂P := by
    obtain ⟨hq,hqb⟩ := stopped_threshold L C.stop C.adapted hr C.before C.left ⟨i,hi⟩
    exact square_compensate hκ (hN i hi) hs hq hsb hqb
  have split : squareAccount L T (Unified.Theory13.live τ U) =
      fun ω => ∑ i ∈ D, A i ω := by
    funext ω
    change (∫ s, discount L s * squareCharge L (Unified.Theory13.live τ U (s,ω)) ∂dt T) =
      ∑ i ∈ D, ∫ s, squareDebit L S (q i) (s,ω) ∂dt T
    rw [← integral_finsetSum D (f := fun i s => squareDebit L S (q i) (s,ω))
      (fun i hi => (station i hi).1 ω)]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    change discount L s * ((2 * S (s,ω) * cutFirst L + cutSecond L) *
      ∑ i ∈ D, q i (s,ω)) =
      ∑ i ∈ D, discount L s * (2 * S (s,ω) * cutFirst L + cutSecond L) * q i (s,ω)
    rw [← mul_assoc,Finset.mul_sum]
  have hj (i) (hi : i ∈ D) : Integrable (J i) P := (station i hi).2.1
  have ha (i) (hi : i ∈ D) : Integrable (A i) P := (station i hi).2.2.1
  change Integrable (fun ω => ∑ i ∈ D, J i ω) P ∧
    Integrable (squareAccount L T (Unified.Theory13.live τ U)) P ∧
    (∫ ω, ∑ i ∈ D, J i ω ∂P) = ∫ ω, squareAccount L T (Unified.Theory13.live τ U) ω ∂P
  rw [split]
  refine ⟨integrable_finsetSum D hj,integrable_finsetSum D ha,?_⟩
  rw [integral_finsetSum D hj,integral_finsetSum D ha]
  exact Finset.sum_congr rfl fun i hi => (station i hi).2.2.2

/-- The inequality implies integrability of the discounted terminal
square, including an overshoot. It is never assumed. -/
theorem square_discounted [F.IsComplete P] (C : CommonDriver L P F N) (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (hf : Nonneg D f) (hR : mass L f < R) (T : ℝ≥0) :
    let G := Killed.drift L
    let X := post G R T (window T N) f
    Integrable (fun ω => discount L T * mass L (X (T,ω)) ^ 2) P ∧
      (∫ ω, discount L T * mass L (X (T,ω)) ^ 2 ∂P) ≤ mass L f ^ 2 := by
  let G := Killed.drift L
  let M := window T N
  let X := post G R T M f
  let U := pre G R T M f
  let τ := stop G R T M f
  have K := killed_at_level C T R hf hR
  have hm : Measurable (fun ω => mass L (X (T,ω))) :=
    measurable_const.mul (Finset.measurable_fun_sum D fun i hi =>
      (K.adapted T i hi).mono (F.le T) le_rfl)
  have hS : Measurable (fun ω => discount L T * mass L (X (T,ω)) ^ 2) :=
    measurable_const.mul (hm.pow_const 2)
  obtain ⟨hj,ha,he⟩ := square_balance_mean hκ (driver_windows C T).2.2.2.1 K
  refine Unified.Theory13.mean_of_balance hS.aestronglyMeasurable
    (ae_of_all _ fun _ => mul_nonneg (discount_mem L T).1.le (sq_nonneg _)) hj ha he ?_
  filter_upwards [good_ae (C.axis T).toSite] with ω h
  obtain ⟨A,hA,hs⟩ := square_rewards_on_record K h
  change discount L T * mass L (X (T,ω)) ^ 2 ≤
    mass L f ^ 2 + layerReward L M τ U ω - squareAccount L T (Unified.Theory13.live τ U) ω
  rw [hs]
  exact square_path hα hκ hf h hA

end SHEUnified.R3
