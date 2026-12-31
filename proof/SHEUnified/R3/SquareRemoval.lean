import SHEUnified.R3.SquareBalance
import SHEUnified.R3.SquareIdentification

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {V W : Start D → ChainField Ω}
    [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P]

/-- At each fixed horizon a deterministic subsequence of the simulated
levels is eventually safe almost surely. Compare actual trajectories
on the same record, then apply Fatou to their discounted squares. -/
theorem square_remove_stops (C : CommonDriver L P F N)
    (H : StrongFamily L P F N V W) (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (x : Start D) (T : ℝ≥0) :
    Integrable (fun ω => discount L T * mass L (V x (T,ω)) ^ 2) P ∧
      (∫ ω, discount L T * mass L (V x (T,ω)) ^ 2 ∂P) ≤ mass L x.val ^ 2 := by
  obtain ⟨b,hb⟩ := countable_cover x
  let A := killedFamily C b x hb
  let E (n : ℕ) := {ω | A.τ T n ω ≤ (T : WithTop ℝ≥0)}
  let S (n : ℕ) (ω : Ω) := discount L T * mass L (A.X T n (T,ω)) ^ 2
  obtain ⟨pos,exit⟩ := family_exit C A T
  obtain ⟨k,hk⟩ := safe_extraction (E := E) pos A.high exit
  have hm (n : ℕ) : Measurable (S n) := by
    have h : Measurable (fun ω => mass L (A.X T n (T,ω))) :=
      measurable_const.mul (Finset.measurable_fun_sum D fun i hi =>
        ((A.chain T n).adapted T i hi).mono (F.le T) le_rfl)
    exact measurable_const.mul (h.pow_const 2)
  have hn (n : ℕ) : 0 ≤ᵐ[P] S n :=
    ae_of_all _ fun _ => mul_nonneg (discount_mem L T).1.le (sq_nonneg _)
  have hi (n : ℕ) : Integrable (S n) P ∧ (∫ ω, S n ω ∂P) ≤ mass L x.val ^ 2 :=
    square_discounted C hα hκ x.property (A.chain T n).above T
  refine safe_fatou (S := fun n => S (k n))
    (fun n => hm (k n)) (fun n => hn (k n)) (fun n => hi (k n)) ?_
  filter_upwards [hk,H.paths,common_simple (fun t => (C.axis t).toSite),
    family_pieces C A T] with ω ok paths atoms pieces
  have tr := trace_of_global T (paths.1 x) atoms.2
    (fun t i _ => (H.nonnegative x (t,ω) i).1) (fun t i _ => (H.nonnegative x (t,ω) i).2)
  filter_upwards [ok] with n hn'
  have ha := pieces (k n) (lt_of_not_ge hn')
  have eq := (trace_agreement tr ha.path atoms.1).1 T le_rfl le_rfl
  have e : mass L (V x (T,ω)) = mass L (A.X T (k n) (T,ω)) :=
    congrArg (L.l * ·) (Finset.sum_congr rfl eq)
  unfold S
  rw [e]

/-- This estimate applies to any family on the model's common driver.
The constant uses the untruncated positive-axis second moment. -/
theorem square_mass_uniform (C : CommonDriver L P F N)
    (H : StrongFamily L P F N V W) (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (x : Start D) {v T : ℝ≥0} (hv : v ≤ T) :
    Integrable (fun ω => mass L (V x (v,ω)) ^ 2) P ∧
      (∫ ω, mass L (V x (v,ω)) ^ 2 ∂P) ≤
        mass L x.val ^ 2 * Real.exp ((T : ℝ) / L.l * fullSecond L.κ) := by
  obtain ⟨hi,he⟩ := square_remove_stops C H hα hκ x v
  have hp := (discount_mem L v).1
  refine ⟨(hi.div_const (discount L v)).congr (ae_of_all _ fun ω =>
    mul_div_cancel_left₀ _ hp.ne'),?_⟩
  rw [integral_const_mul] at he
  have hb := (mul_le_mul_of_nonneg_right
    (discount_antitone L (NNReal.coe_le_coe.mpr hv))
    (integral_nonneg (μ := P) fun ω => sq_nonneg (mass L (V x (v,ω))))).trans he
  have heq : discount L T * Real.exp ((T : ℝ) / L.l * fullSecond L.κ) = 1 := by
    rw [discount,squareCost,← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hr := mul_le_mul_of_nonneg_right hb (Real.exp_pos ((T : ℝ) / L.l * fullSecond L.κ)).le
  rwa [mul_comm (discount L T),mul_assoc,heq,mul_one] at hr

end SHEUnified.R3
