import Unified.Local20.Construct
import Unified.Local20.Unweight
import Unified.Local20.BandLimit

/-! Predictable fixed points for arbitrary deterministic mark restrictions.
The contraction constant is independent of the restriction. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set Point}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {H : ℝ≥0 → Ω → ℝ → Hilbert} {M : ℝ≥0 → Ω → Hilbert}
variable {b X Y : Ω → Field} {V : Ω → Hilbert} {N : ℝ≥0 → Ω → Hilbert}

theorem step_half (hS : MeasurableSet S)
    (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (p : Tail.Pred F (readField (linearInput b X))) (hx : FiniteWeighted P 2 X)
    (j : Tail.Jump e D (driver (linearInput b X)) 0 1 S M) :
    Half P (F 0) X (M 1) := by
  have hm : ∀ᵐ ω ∂P, Measurable (linearInput b X ω) := by
    filter_upwards [hb.meas,hx.meas] with ω h k using h.mul k
  exact linear_half a.property.1 a.property.2.le hb hx (jump_moment_set hS j p hm)
    ((j.1 1).mono (F.le _) le_rfl)

theorem diff_half (hS : MeasurableSet S)
    (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (pb : Tail.Pred F (readField b)) (p : Tail.Pred F (readField X))
    (q : Tail.Pred F (readField Y)) (hx : FiniteWeighted P 2 X) (hy : FiniteWeighted P 2 Y)
    (j : Tail.Jump e D (driver (linearInput b X)) 0 1 S M)
    (k : Tail.Jump e D (driver (linearInput b Y)) 0 1 S N) :
    Half P (F 0) (X-Y) (M 1 - N 1) := by
  have hd := finite_sub_pred p q hx hy
  have pd := linear_pred pb (pred_sub p q)
  have hf := linear_clock_finite a.property.1 a.property.2.le (threshold_pos _ _).le hb hd
  obtain ⟨L,l⟩ := Tail.jump_exists e D (driver_pred pd) hS hf
  have he : M 1 - N 1 =ᵐ[P] L 1 := by
    apply terminal_sub e
    intro i
    have hi := (j.2.2 i).sub (k.2.2 i)
    have hr :
        markedSlice (fun ω s z => Tail.component e (driver (linearInput b X)) i s ω z) 0 1 S -
        markedSlice (fun ω s z => Tail.component e (driver (linearInput b Y)) i s ω z) 0 1 S =
        markedSlice (fun ω s z => Tail.component e (driver (linearInput b (X-Y))) i s ω z) 0 1 S := by
      funext w
      simp only [input_sub, Pi.sub_apply, markedSlice, Tail.component, indicator, driver_sub,
        ite_eq_left le_top, sub_mul]
      split <;> simp
    rw [hr] at hi
    filter_upwards [hi.unique (l.2.2 i)] with ω hω _ using hω 1
  obtain ⟨hl,h⟩ := step_half hS hb pd hd l
  refine ⟨hl.congr he.symm,fun G hG => ?_⟩
  exact (integral_congr_ae ((ae_restrict_of_ae he).mono fun _ hω => congrArg norm hω)).trans_le
    (h G hG)

theorem construct (e : HilbertBasis ι ℝ Hilbert) (D : MarkedPRM a P F)
    (hS : MeasurableSet S) (h0 : Measurable[F 0] V) (hs : Integrable V P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b)) :
    ∃ X M, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧
      Tail.Jump e D (driver (linearInput b X)) 0 1 S M ∧ Mild P V M X := by
  refine carrier_fixed hs (fun X M => Tail.Jump e D (driver (linearInput b X)) 0 1 S M)
    ?_ ?_ (fun _ _ p q hx hy _ _ j k => diff_half hS hb pb p q hx hy j k)
  · intro X p hx
    have hf := linear_clock_finite a.property.1 a.property.2.le (threshold_pos _ _).le hb hx
    obtain ⟨M,j⟩ := Tail.jump_exists e D (driver_pred (linear_pred pb p)) hS hf
    exact ⟨M,j,(step_half hS hb (linear_pred pb p) hx j).1⟩
  intro X p hx M j
  have hf := linear_clock_finite a.property.1 a.property.2.le (threshold_pos _ _).le hb hx
  have h := Past.jump_obs_set hS h0 (linear_pred pb p) hf j
  exact ⟨Past.read (V + M 1), Past.read_pred h, ae_of_all _ (Past.read_meas h),
    ae_of_all _ (Past.read_rep (V + M 1))⟩

end Unified.Local20.Band

#check Unified.Local20.Band.construct
#print axioms Unified.Local20.Band.step_half
#print axioms Unified.Local20.Band.diff_half
#print axioms Unified.Local20.Band.construct
