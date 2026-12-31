import Unified.Local20.BandFixed
import Unified.Local20.LinearMean
import Unified.Local20.RemoveCut

/-! Stability across mark truncations on the original PRM. -/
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
variable {b X Y : Ω → Field} {V : Ω → Hilbert} {N Z : ℝ≥0 → Ω → Hilbert}

theorem split_terminal
    (j : Tail.Jump e D H 0 1 univ M) (k : Tail.Jump e D H 0 1 S N)
    (l : Tail.Jump e D H 0 1 Sᶜ Z) :
    M 1 - N 1 =ᵐ[P] Z 1 := by
  apply terminal_sub e
  intro i
  have hi := (j.2.2 i).sub (k.2.2 i)
  have hr (A : Ω → ℝ≥0 → ℝ → ℝ) :
      markedSlice A 0 1 univ - markedSlice A 0 1 S = markedSlice A 0 1 Sᶜ := by
    funext w
    by_cases hw : w.2 ∈ S <;> simp [markedSlice,indicator,hw]
  rw [hr] at hi
  filter_upwards [hi.unique (l.2.2 i)] with ω hω _ using hω 1

theorem error_bound (hS : MeasurableSet S)
    (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (pb : Tail.Pred F (readField b)) (p : Tail.Pred F (readField X))
    (q : Tail.Pred F (readField Y)) (hx : FiniteWeighted P 2 X) (hy : FiniteWeighted P 2 Y)
    (j : Tail.Jump e D (driver (linearInput b X)) 0 1 univ M)
    (k : Tail.Jump e D (driver (linearInput b Y)) 0 1 S N)
    (l : Tail.Jump e D (driver (linearInput b X)) 0 1 Sᶜ Z)
    (u : Mild P V M X) (v : Mild P V N Y) :
    (∫ ω, normAt 2 (X-Y) ω ∂P) ≤ 2 * ∫ ω, ‖Z 1 ω‖ ∂P := by
  have hp := linear_pred pb p
  have hf := linear_clock_finite a.property.1 a.property.2.le (threshold_pos _ _).le hb hx
  obtain ⟨L,hl⟩ := Tail.jump_exists e D (driver_pred hp) hS hf
  have hz := (step_half hS.compl hb hp hx l).1.norm
  obtain ⟨hi,ht⟩ := diff_half hS hb pb p q hx hy hl k
  specialize ht univ MeasurableSet.univ
  rw [Measure.restrict_univ] at ht
  have he : normAt 2 (X-Y) ≤ᵐ[P] (fun ω => ‖Z 1 ω‖ + ‖(L 1 - N 1) ω‖) := by
    filter_upwards [mild_sub u v,split_terminal j hl l] with ω hw he
    have hn : ‖(M 1 - N 1) ω‖ = normAt 2 (X-Y) ω := by
      simpa only [toReal_eNorm,normAt,wNorm] using congrArg ENNReal.toReal (weighted_two_norm hw)
    rw [← hn,← he,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have ha := integral_mono_ae (finite_sub_pred p q hx hy).integrable (hz.add hi.norm) he
  simp only [Pi.add_apply] at ha
  rw [integral_add hz hi.norm] at ha
  linarith

theorem convergence {Y : ℕ → Ω → Field} {N : ℕ → ℝ≥0 → Ω → Hilbert}
    (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (pb : Tail.Pred F (readField b)) (p : Tail.Pred F (readField X))
    (q : ∀ n, Tail.Pred F (readField (Y n))) (hx : FiniteWeighted P 2 X)
    (hy : ∀ n, FiniteWeighted P 2 (Y n))
    (j : Tail.Jump e D (driver (linearInput b X)) 0 1 univ M)
    (k : ∀ n, Tail.Jump e D (driver (linearInput b (Y n))) 0 1 (band n) (N n))
    (u : Mild P V M X) (v : ∀ n, Mild P V (N n) (Y n)) :
    Tendsto (fun n => ∫ ω, normAt 2 (X-Y n) ω ∂P) atTop (𝓝 0) := by
  have hp := driver_pred (linear_pred pb p)
  have hf := linear_clock_finite a.property.1 a.property.2.le (threshold_pos _ _).le hb hx
  have hc := linear_clock_mean a.property.1 a.property.2.le (threshold_pos _ _).le hb hx
  choose Z l using fun n => Tail.jump_exists e D hp (band_meas n).compl hf
  have h : Tendsto (fun n => ∫ ω, ‖Z n 1 ω‖ ∂P) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (omitted_L1 hp hf hc l)
    rw [ENNReal.toReal_zero] at ht
    exact ht.congr fun n => (integral_norm_eq_lintegral_eNorm
      (((l n).1 1).mono (F.le _) le_rfl).aestronglyMeasurable).symm
  have ht := h.const_mul 2
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => wNorm_nonneg _ _)
    (fun n => error_bound (band_meas n) hb pb p (q n) hx (hy n) j (k n) (l n) u (v n))

end Unified.Local20.Band

#check Unified.Local20.Band.convergence
#print axioms Unified.Local20.Band.split_terminal
#print axioms Unified.Local20.Band.error_bound
#print axioms Unified.Local20.Band.convergence
