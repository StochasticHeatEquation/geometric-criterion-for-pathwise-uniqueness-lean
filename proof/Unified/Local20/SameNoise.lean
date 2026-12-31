import Unified.Local20.Contraction
import Unified.LipWhite
import Unified.LipJump

/-!
Same-noise subtraction for the prescribed white and stable drivers.
Take the deterministic comparison time 1 and the never-occurring stop
in the project's locality theorems. No random stopping identity is assumed.
-/

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a B : ℝ} {b U V R H J : Ω → Field} {M N L : ℝ≥0 → Ω → Hilbert}

def linearInput (b V : Ω → Field) (ω : Ω) := b ω * V ω

omit m in
theorem forcing_sub (b U V R : Ω → Field) :
    forcing b U R - linearInput b V = forcing b (U - V) R := by
  funext ω p
  change b ω p * U ω p + R ω p - b ω p * V ω p =
    b ω p * (U ω p - V ω p) + R ω p
  ring

theorem forcing_clock_finite (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    (hb : Coefficient P B b) (hx : FiniteWeighted P 2 U) (hr : FiniteWeighted P a R) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 (driver (forcing b U R)) ω ≠ ∞ := by
  filter_upwards [hb.meas,hb.bound,hx.meas,hx.finite,hr.meas,hr.finite]
    with ω hbm hbb hum huf hrm hrf
  have hm : Measurable (forcing b U R ω) := (hbm.mul hum).add hrm
  have hc := clock_mixed_real ha ha' hB (b := b ω) (f := U ω) (R := R ω)
    (hbb.mono fun _ h => (abs_of_nonneg h.1).trans_le h.2) (hbm.mul hum) hrm huf hrf
  have ht := hc.trans_lt ENNReal.ofReal_lt_top
  change eLpNorm' (emission (forcing b U R ω)) a slab < ∞ at ht
  rw [← driver_clock hm a] at ht
  intro he
  have ha₀ := zero_lt_one.trans ha
  rw [he, ENNReal.top_rpow_of_pos (by positivity)] at ht
  exact lt_irrefl _ ht

theorem zero_weighted (P : Measure Ω) (ha : 0 < a) :
    FiniteWeighted P a (0 : Ω → Field) := by
  have hz : weight • (0 : Field) = 0 := by funext p; exact mul_zero (weight p)
  refine ⟨ae_of_all _ fun _ => measurable_const, ?_, ?_⟩
  · simp only [Pi.zero_apply, hz, eLpNorm'_zero ha]
    simp
  · have h : normAt a (0 : Ω → Field) = 0 := by
      funext ω
      simp only [normAt, wNorm, Pi.zero_apply, hz, eLpNorm'_zero ha, ENNReal.toReal_zero]
    rw [h]
    exact integrable_zero _ _ _

omit m in
theorem forcing_zero (b U : Ω → Field) :
    forcing b U 0 = linearInput b U := by
  funext ω
  exact add_zero _

theorem linear_clock_finite (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    (hb : Coefficient P B b) (hx : FiniteWeighted P 2 U) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 (driver (linearInput b U)) ω ≠ ∞ := by
  rw [← forcing_zero]
  exact forcing_clock_finite ha ha' hB hb hx (zero_weighted P (zero_lt_one.trans ha))

theorem pred_sub (p : Tail.Pred F (readField H)) (q : Tail.Pred F (readField J)) :
    Tail.Pred F (readField (H - J)) := by
  unfold Tail.Pred at *
  exact p.sub q

omit m in
theorem driver_late (H : Ω → Field) {s : ℝ≥0} (ω : Ω) (z : ℝ) (hs : 1 < s) :
    driver H s ω z = 0 := by
  have ht : (1:ℝ) < s := by exact_mod_cast hs
  have hn : (s:ℝ) ∉ Icc (0:ℝ) 1 := fun h => ht.not_ge h.2
  simp [driver, emission, atom, hn]

omit m in
theorem driver_sub (H J : Ω → Field) (x : Hilbert) (s : ℝ≥0) (ω : Ω) (z : ℝ) :
    inner ℝ x (driver (H-J) s ω z) = if (s : WithTop ℝ≥0) ≤ ⊤ then
      inner ℝ x (driver H s ω z) - inner ℝ x (driver J s ω z) else 0 := by
  simp only [driver, emission, Pi.sub_apply, sub_smul, inner_sub_right, ite_eq_left le_top]

theorem never (F : Filtration ℝ≥0 m) :
    IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) :=
  fun _ => by simp only [MeasurableSet.const]

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}

theorem terminal_sub (basis : HilbertBasis ι ℝ Hilbert)
    (he : ∀ i, ∀ᵐ ω ∂P, ((1:ℝ≥0) : WithTop ℝ≥0) ≤ ⊤ →
      inner ℝ (basis i) (M 1 ω) - inner ℝ (basis i) (N 1 ω) =
        inner ℝ (basis i) (L 1 ω)) :
    (M 1 - N 1) =ᵐ[P] L 1 := by
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, Pi.sub_apply, inner_sub_right]
  exact hw i le_top

private theorem moment_sub {k : ℝ}
    (hj : Moment P m₀ a k (H - J) (L 1)) (basis : HilbertBasis ι ℝ Hilbert)
    (he : ∀ i, ∀ᵐ ω ∂P, ((1:ℝ≥0) : WithTop ℝ≥0) ≤ ⊤ →
      inner ℝ (basis i) (M 1 ω) - inner ℝ (basis i) (N 1 ω) =
        inner ℝ (basis i) (L 1 ω)) :
    Moment P m₀ a k (H - J) (M 1 - N 1) := by
  have h := terminal_sub (M := M) (N := N) (L := L) basis he
  intro G hG
  refine le_trans (le_of_eq ?_) (hj G hG)
  exact lintegral_congr_ae ((ae_restrict_of_ae h).mono fun _ hw => congrArg (‖·‖ₑ) hw)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_sub_moment {W : WhiteNoise P F}
    (p : Tail.Pred F (readField H)) (q : Tail.Pred F (readField J))
    {f : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver H) ω ≠ ∞}
    {g : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver J) ω ≠ ∞}
    (hM : Tail.Walsh W e (driver_pred p) f M) (hN : Tail.Walsh W e (driver_pred q) g N)
    (hm : ∀ᵐ ω ∂P, Measurable ((H-J) ω))
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver (H-J)) ω ≠ ∞) :
    Moment P (F 0) 2 (Tail.gaussConst 1) (H-J) (M 1 - N 1) := by
  obtain ⟨L,hL⟩ := Tail.walsh_exists e W (driver_pred (pred_sub p q)) hf
  refine moment_sub (walsh_moment hL hm) e fun i => ?_
  exact Couple.white_before (t := 1) (never F) hM hN hL (e i) (driver_sub H J (e i))
    (fun s ω z hs => by simp [driver_late H ω z hs, driver_late J ω z hs])

theorem jump_sub_moment {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (p : Tail.Pred F (readField H)) (q : Tail.Pred F (readField J))
    (f : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver H) ω ≠ ∞)
    (g : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver J) ω ≠ ∞)
    (hM : Tail.Jump e D (driver H) 0 1 univ M) (hN : Tail.Jump e D (driver J) 0 1 univ N)
    (hm : ∀ᵐ ω ∂P, Measurable ((H-J) ω))
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 (driver (H-J)) ω ≠ ∞) :
    Moment P (F 0) α.val (stableCost α) (H-J) (M 1 - N 1) := by
  have pd := pred_sub p q
  obtain ⟨L,hL⟩ := Tail.jump_exists e D (driver_pred pd) MeasurableSet.univ hf
  refine moment_sub (jump_moment hL pd hm) e fun i => ?_
  exact Couple.jump_before (t := 1) (never F) (driver_pred p) (driver_pred q)
    (driver_pred pd) f g hf hM hN hL (e i) (driver_sub H J (e i))
    (fun s ω z hs => by simp [driver_late H ω z hs, driver_late J ω z hs])

end Unified.Local20

#print axioms Unified.Local20.walsh_sub_moment
#print axioms Unified.Local20.jump_sub_moment
