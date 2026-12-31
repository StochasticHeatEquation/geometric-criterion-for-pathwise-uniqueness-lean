import Unified.Local20.Comparison
import Unified.Local20.RawClock

/-! Exact signed initial datum and actual residual for two given
solutions on one noise. Both drivers use the same terminal time. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {S T : Ω → Hilbert} {X Y b H J : Ω → Field}
    {M N L : ℝ≥0 → Ω → Hilbert} {B : ℝ}

def remainder (b X Y H J : Ω → Field) := H - J - linearInput b (X - Y)

omit m in
theorem residual_eq (b X Y H J : Ω → Field) :
    forcing b (X-Y) (remainder b X Y H J) = H - J := by
  funext ω
  change linearInput b (X-Y) ω + ((H-J) ω - linearInput b (X-Y) ω) = (H-J) ω
  rw [add_comm,sub_add_cancel]

theorem difference_mild (hu : Mild P S M X) (hv : Mild P T N Y)
    (he : (M 1 - N 1) =ᵐ[P] L 1) : Mild P (S-T) L (X-Y) := by
  filter_upwards [hu,hv,he] with ω hw hv' h
  have eq : (S-T) ω + L 1 ω = (S ω + M 1 ω) - (T ω + N 1 ω) := by
    rw [← h,Pi.sub_apply,Pi.sub_apply]
    exact sub_add_sub_comm ..
  rw [eq]
  filter_upwards [Lp.coeFn_sub (S ω + M 1 ω) (T ω + N 1 ω),hw,hv'] with p hd hp hq
  rw [hd,Pi.sub_apply,hp,hq]
  exact (mul_sub (weight p) (X ω p) (Y ω p)).symm

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

omit [Countable ι] in
private theorem transport_walsh {W : WhiteNoise P F} {A C : Ω → Field}
    (eq : A = C)
    (ha : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver A) ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver C) ω ≠ ∞)
    (h : ∃ (L : ℝ≥0 → Ω → Hilbert) (r : Tail.Pred F (readField C)), Tail.Walsh W e (driver_pred r) hc L ∧
      Mild P (S-T) L (X-Y)) :
    ∃ (L : ℝ≥0 → Ω → Hilbert) (r : Tail.Pred F (readField A)), Tail.Walsh W e (driver_pred r) ha L ∧
      Mild P (S-T) L (X-Y) := by
  subst A
  exact h

theorem walsh_signed {W : WhiteNoise P F}
    (hB : 0 ≤ B) (hb : Coefficient P B b)
    (hu : Mild P S M X) (hv : Mild P T N Y)
    (hd : FiniteWeighted P 2 (X-Y)) (hr : FiniteWeighted P 2 (remainder b X Y H J))
    (p : Tail.Pred F (readField H)) (q : Tail.Pred F (readField J))
    {f : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}
    {g : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver J) ω ≠ ∞}
    (j : Tail.Walsh W e (driver_pred p) f M) (k : Tail.Walsh W e (driver_pred q) g N) :
    ∃ (L : ℝ≥0 → Ω → Hilbert) (r : Tail.Pred F (readField (forcing b (X-Y) (remainder b X Y H J)))),
      Tail.Walsh W e (driver_pred r)
        (forcing_clock_finite (by norm_num) le_rfl hB hb hd hr) L ∧
        Mild P (S-T) L (X-Y) := by
  have hf := forcing_clock_finite (by norm_num) le_rfl hB hb hd hr
  rw [residual_eq] at hf
  have h : ∃ (L : ℝ≥0 → Ω → Hilbert) (r : Tail.Pred F (readField (H-J))),
      Tail.Walsh W e (driver_pred r) hf L ∧ Mild P (S-T) L (X-Y) := by
    obtain ⟨L,l⟩ := Tail.walsh_exists e W (driver_pred (pred_sub p q)) hf
    refine ⟨L,pred_sub p q,l,difference_mild hu hv (terminal_sub e fun i => ?_)⟩
    exact Couple.white_before (t := 1) (never F) j k l (e i) (driver_sub H J (e i))
      (fun s ω z hs => by simp [driver_late H ω z hs,driver_late J ω z hs])
  exact transport_walsh (residual_eq b X Y H J)
    (forcing_clock_finite (by norm_num) le_rfl hB hb hd hr) hf h

theorem jump_signed {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hB : 0 ≤ B) (hb : Coefficient P B b)
    (hu : Mild P S M X) (hv : Mild P T N Y)
    (hd : FiniteWeighted P 2 (X-Y)) (hr : FiniteWeighted P α.val (remainder b X Y H J))
    (p : Tail.Pred F (readField H)) (q : Tail.Pred F (readField J))
    (f : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver H) ω ≠ ∞)
    (g : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver J) ω ≠ ∞)
    (j : Tail.Jump e D (driver H) 0 1 univ M) (k : Tail.Jump e D (driver J) 0 1 univ N) :
    ∃ L, Tail.Jump e D (driver (forcing b (X-Y) (remainder b X Y H J))) 0 1 univ L ∧
        Mild P (S-T) L (X-Y) := by
  have hf := forcing_clock_finite α.property.1 α.property.2.le hB hb hd hr
  rw [residual_eq] at hf ⊢
  have r := driver_pred (pred_sub p q)
  obtain ⟨L,l⟩ := Tail.jump_exists e D r MeasurableSet.univ hf
  refine ⟨L,l,difference_mild hu hv (terminal_sub e fun i => ?_)⟩
  exact Couple.jump_before (t := 1) (never F) (driver_pred p) (driver_pred q)
    r f g hf j k l (e i) (driver_sub H J (e i))
    (fun s ω z hs => by simp [driver_late H ω z hs,driver_late J ω z hs])

end Unified.Local20

#check Unified.Local20.walsh_signed
#check Unified.Local20.jump_signed
#print axioms Unified.Local20.walsh_signed
#print axioms Unified.Local20.jump_signed
