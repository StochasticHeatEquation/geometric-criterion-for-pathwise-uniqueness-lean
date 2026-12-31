import Unified.ConvStable
import Unified.MildRestart

/-! Locality of scalar reads of a difference of Hilbert-valued compensated
integrals. Only the scalar fields need to vanish beyond the observation time. -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Couple
open Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {t T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

private theorem compensated_before {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hτ : IsStoppingTime F τ) (hi : Compensated D g I) (hj : Compensated D f J)
    (he : ∀ z : Ω × Point, f z = if (z.2.1 : WithTop ℝ≥0) ≤ τ z.1 then g z else 0)
    (hz : ∀ z : Ω × Point, t < z.2.1 → g z = 0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → I T ω = J T ω := by
  have hfin (ω : Ω) : min (τ ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne
  let σ := fun ω => (min (τ ω) (t : WithTop ℝ≥0)).untop (hfin ω)
  have hσ (ω : Ω) : (σ ω : WithTop ℝ≥0) = min (τ ω) (t : WithTop ℝ≥0) :=
    WithTop.coe_untop _ _
  have hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := by
    simp_rw [hσ]
    exact hτ.min_const t
  have ha : (futureSet t univ).indicator g = 0 := by
    funext z
    by_cases h : z ∈ futureSet t univ
    · exact (indicator_of_mem h g).trans (hz z h.1)
    · exact indicator_of_notMem h g
  have hb : g - (later σ).indicator g = f := by
    funext z
    rw [he, Pi.sub_apply]
    by_cases ht : t < z.2.1
    · rw [hz z ht, ite_self]
      by_cases hh : z ∈ later σ <;> simp [hh,hz z ht]
    have heq : z ∈ later σ ↔ ¬ (z.2.1 : WithTop ℝ≥0) ≤ τ z.1 := by
      change σ z.1 < z.2.1 ↔ _
      rw [← not_le, ← WithTop.coe_le_coe, hσ, le_min_iff, WithTop.coe_le_coe,
        and_iff_left (le_of_not_gt ht)]
    by_cases h : (z.2.1 : WithTop ℝ≥0) ≤ τ z.1
    · rw [ite_eq_left h, indicator_of_notMem (mt heq.mp (not_not.mpr h)),sub_zero]
    · rw [ite_eq_right h, indicator_of_mem (heq.mpr h),sub_self]
  have hc := hi.after t
  have hd := hi.sub (hi.after_stop hs)
  rw [ha] at hc
  rw [hb] at hd
  filter_upwards [hc.unique (Compensated.zero D), hd.unique hj] with ω hw hv
  intro h
  have hst : σ ω = t := WithTop.coe_eq_coe.mp ((hσ ω).trans (min_eq_right h))
  have hz' : I T ω - I (min t T) ω = 0 := hw T
  simpa only [Pi.sub_apply,hst,hz',sub_zero] using hv T

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {H K J : ℝ≥0 → Ω → ℝ → E} {M N L : ℝ≥0 → Ω → E}

theorem jump_before (hτ : IsStoppingTime F τ)
    (pH : Tail.Pred F H) (pK : Tail.Pred F K) (pJ : Tail.Pred F J)
    (fH : ∀ᵐ ω ∂P, Tail.clock a.val 0 T H ω ≠ ∞)
    (fK : ∀ᵐ ω ∂P, Tail.clock a.val 0 T K ω ≠ ∞)
    (fJ : ∀ᵐ ω ∂P, Tail.clock a.val 0 T J ω ≠ ∞)
    (hM : Tail.Jump b D H 0 T univ M) (hN : Tail.Jump b D K 0 T univ N)
    (hL : Tail.Jump b D J 0 T univ L) (x : E)
    (he : ∀ s ω y, inner ℝ x (J s ω y) = if (s : WithTop ℝ≥0) ≤ τ ω then
      inner ℝ x (H s ω y) - inner ℝ x (K s ω y) else 0)
    (hz : ∀ s ω y, t < s → inner ℝ x (H s ω y) = 0 ∧ inner ℝ x (K s ω y) = 0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ x (M T ω) - inner ℝ x (N T ω) = inner ℝ x (L T ω) := by
  have hi := (hM.scalarize pH MeasurableSet.univ fH x).sub
    (hN.scalarize pK MeasurableSet.univ fK x)
  have hj := hL.scalarize pJ MeasurableSet.univ fJ x
  refine compensated_before (t := t) (T := T) hτ hi hj ?_ ?_
  · intro z
    simp only [markedSlice,Pi.sub_apply]
    by_cases hm : z.2 ∈ univ ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
    · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm, he]
      by_cases h : (z.2.1 : WithTop ℝ≥0) ≤ τ z.1
      · rw [ite_eq_left h, ite_eq_left h, sub_mul]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm,
        sub_self,ite_self]
  · intro z h
    obtain ⟨h₁,h₂⟩ := hz z.2.1 z.1 z.2.2.1 h
    simp [markedSlice,indicator,h₁,h₂]

end Unified.Couple
