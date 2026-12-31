import Unified.Local17.NormalizedWeights

/-!
Independent two-weight conclusion (review 23, 25b7dffd normalized-resolvent-
bounds-proof).  This supplies one constant for both exponents and all
lengths, including the full limit.  The two drift estimates need only hold
outside the same box.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local17

variable {E : Type*} [MeasurableSpace E] {P : Kernel E E} {Y Z : E → ℝ}
    {q r M : ℝ}

theorem measurable_weight (my : Measurable Y) (mz : Measurable Z) (p : ℝ) (m : ℕ) :
    Measurable (weight Y Z p m) :=
  (my.pow_const p).div ((measurable_const.add mz).pow_const m)

theorem measurable_probe (mz : Measurable Z) : Measurable (probe ∘ Z) :=
  mz.mul mz.neg.exp

/-- Omitted mass at the cemetery state is allowed. -/
theorem subprob_const (sub : ∀ x, P x univ ≤ 1) (x : E) :
    Integrable (fun _ => (1 : ℝ)) (P x) ∧ act P (fun _ => 1) x ≤ 1 := by
  let _ : IsFiniteMeasure (P x) := ⟨(sub x).trans_lt ENNReal.one_lt_top⟩
  refine ⟨integrable_const _, ?_⟩
  rw [act, integral_const, smul_eq_mul, mul_one, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (sub x)).trans_eq ENNReal.toReal_one

theorem probe_iterable (mz : Measurable Z) (hz : ∀ x, 0 ≤ Z x)
    (sub : ∀ x, P x univ ≤ 1) (n : ℕ) (x : E) :
    Integrable ((act P)^[n] (probe ∘ Z)) (P x) := by
  have h := iterate_bound (P := P) (g := fun _ => 1) (measurable_probe mz)
    (fun y => (probe_bounds (hz y)).1) (fun y => (probe_bounds (hz y)).2.2)
    (fun y => (subprob_const sub y).1) zero_le_one
    (fun y => by simpa only [one_mul] using (subprob_const sub y).2) n
  exact (h.2 x).2

theorem integrable_weight (my : Measurable Y) (mz : Measurable Z)
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (sub : ∀ x, P x univ ≤ 1) (iy : ∀ x, Integrable Y (P x))
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (m : ℕ) (x : E) :
    Integrable (weight Y Z p m) (P x) := by
  apply ((subprob_const sub x).1.add (iy x)).mono_nonneg
    (measurable_weight my mz p m).aestronglyMeasurable
      (ae_of_all _ fun y => (weight_pos hy hz p m y).le)
  refine ae_of_all _ fun y => (weight_le hy hz p m y).trans ?_
  change Y y ^ p ≤ 1 + Y y
  rcases le_total (Y y) 1 with h|h
  · exact (Real.rpow_le_one (hy y).le h hp.1).trans (le_add_of_nonneg_right (hy y).le)
  · exact ((Real.rpow_le_rpow_of_exponent_le h hp.2).trans_eq
      (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)

def admissibleSum (P : Kernel E E) (Y Z : E → ℝ) (r l D : ℝ) (h : E → ℝ) : Prop :=
  r < l ∧ 1 ≤ D ∧ HasWeightedNorm (mainWeight Y Z) h D ∧
    WeightedLimit (mainWeight Y Z) (sums P (probe ∘ Z) l) h

theorem resolvent_weight_domination (mz : Measurable Z)
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x) (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x)
    (sub : ∀ x, P x univ ≤ 1) (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M)
    (iw : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ x, Integrable (auxWeight Y Z u) (P x))
    (drift : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act P (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l D : ℝ) (h : E → ℝ), admissibleSum P Y Z r l D h →
      ∀ x, (∀ n, 0 ≤ normalize D (sums P (probe ∘ Z) l n) x ∧
        ∀ u ∈ ({1/8, 3/8} : Set ℝ), normalize D (sums P (probe ∘ Z) l n) x ≤
          B * auxWeight Y Z u x) ∧
      normalize D h x / mainWeight Y Z x ≤
        B * min (Y x ^ (1/8 : ℝ)) (Y x ^ (-(1/8) : ℝ)) := by
  have hv := weight_pos hy hz (1/4) 8
  have hj (x) := (probe_bounds (hz x)).1
  have one := fun (u : ℝ) (hu : u ∈ ({1/8, 3/8} : Set ℝ)) => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by
      rcases (show u = 1/8 ∨ u = 3/8 from hu) with rfl|rfl <;> constructor <;> norm_num
    exact normalized_domination (J := probe ∘ Z) hq hr hv
      (fun x => (weight_pos hy hz u 12 x).le) hj (probe_iterable mz hz sub)
      (iw u hu) (probe_le_aux hy hz hyz hu') (main_le_aux_on_box hy hz hyz hm hu'.1)
      (drift u hu)
  obtain ⟨a, ha, ba⟩ := one (1/8) (by simp)
  obtain ⟨b, hb, bb⟩ := one (3/8) (by simp)
  let B := max a b
  have bp : 0 ≤ B := ha.trans (le_max_left _ _)
  refine ⟨B, bp, ?_⟩
  rintro l D h ⟨hl, hd, hn, hs⟩ x
  have lo := ba l D h hl hd hn hs x
  have hi := bb l D h hl hd hn hs x
  have low (u : ℝ) : 0 ≤ auxWeight Y Z u x := (weight_pos hy hz u 12 x).le
  constructor
  · intro n
    refine ⟨(normalized_bounds hv hj ((hq.trans_lt hr).trans hl) (zero_lt_one.trans_le hd)
      hn (hs.pointwise hv) n x).1, ?_⟩
    intro u hu
    rcases (show u = 1/8 ∨ u = 3/8 from hu) with rfl|rfl
    · exact (lo.1 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (low _))
    · exact (hi.1 n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (low _))
  · have bound (u : ℝ) (hu : normalize D h x ≤ B * auxWeight Y Z u x) :
        normalize D h x / mainWeight Y Z x ≤ B * Y x ^ (u - 1/4) := by
      apply (div_le_iff₀ (hv x)).mpr
      rw [mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left (ratio_aux hy hz u x) bp)
    rw [mul_min_of_nonneg _ _ bp]
    apply le_min
    · simpa only [show (3/8 - 1/4 : ℝ) = 1/8 by norm_num] using
        bound (3/8) (hi.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (low _)))
    · simpa only [show (1/8 - 1/4 : ℝ) = -(1/8) by norm_num] using
        bound (1/8) (lo.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (low _)))

end Unified.Local17
