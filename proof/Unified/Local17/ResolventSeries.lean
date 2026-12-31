import Unified.Local17.PositiveResolventGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Ring

/-!
Partial sums and their normalization, for the two resolvent components at
25b7dffd.  The sum of length N+1 includes indices 0 through N.  The
normalizer is always the norm of the full sum.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {E : Type*}

/-- Epsilon form, avoiding the real supremum convention for an unbounded set. -/
def WeightedLimit (V : E → ℝ) (u : ℕ → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |u n x - f x| ≤ ε * V x

theorem WeightedLimit.pointwise {V : E → ℝ} {u : ℕ → E → ℝ} {f : E → ℝ}
    (h : WeightedLimit V u f) (hV : ∀ x, 0 < V x) (x : E) :
    Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2 / V x) (div_pos (half_pos hε) (hV x))] with n hn
  rw [Real.dist_eq]
  exact (hn x).trans_lt (by rw [div_mul_cancel₀ _ (hV x).ne']; exact half_lt_self hε)

def normalize (D : ℝ) (f : E → ℝ) (x : E) := f x / D

theorem HasWeightedNorm.normalize_one {V f : E → ℝ} {D : ℝ}
    (h : HasWeightedNorm V f D) (hD : 0 < D) :
    HasWeightedNorm V (normalize D f) 1 := by
  have eq (x) : |normalize D f x| / V x = (|f x| / V x) / D := by
    rw [normalize, abs_div, abs_of_pos hD, div_right_comm]
  constructor
  · rintro _ ⟨x, rfl⟩
    change |normalize D f x| / V x ≤ 1
    rw [eq, div_le_iff₀ hD, one_mul]
    exact h.1 (mem_range_self x)
  · intro c hc
    apply (mul_le_mul_iff_left₀ hD).mp
    rw [one_mul]
    apply h.2
    rintro _ ⟨x, rfl⟩
    rw [← div_le_iff₀ hD, ← eq]
    exact hc (mem_range_self x)

variable [MeasurableSpace E] {P : Kernel E E} {J V h : E → ℝ} {l D : ℝ}

def terms (P : Kernel E E) (J : E → ℝ) (l : ℝ) (n : ℕ) (x : E) : ℝ :=
  l⁻¹ ^ n * (act P)^[n] J x

def sums (P : Kernel E E) (J : E → ℝ) (l : ℝ) (N : ℕ) (x : E) : ℝ :=
  ∑ n ∈ Finset.range N, terms P J l n x

theorem measurable_iterate (mJ : Measurable J) (n : ℕ) :
    Measurable ((act P)^[n] J) := by
  induction n with
  | zero => exact mJ
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_act ih

theorem measurable_sums (mJ : Measurable J) (N : ℕ) :
    Measurable (sums P J l N) :=
  Finset.measurable_fun_sum _ fun n _ => measurable_const.mul (measurable_iterate mJ n)

theorem iterate_nonneg (hJ : ∀ x, 0 ≤ J x) (n : ℕ) (x : E) :
    0 ≤ (act P)^[n] J x := by
  induction n generalizing x with
  | zero => exact hJ x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact integral_nonneg ih

theorem terms_nonneg (hJ : ∀ x, 0 ≤ J x) (hl : 0 < l) (n : ℕ) (x : E) :
    0 ≤ terms P J l n x :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hl.le) _) (iterate_nonneg hJ n x)

theorem sums_bounds (hJ : ∀ x, 0 ≤ J x) (hl : 0 < l)
    (lim : ∀ x, Tendsto (fun N => sums P J l N x) atTop (𝓝 (h x))) (N : ℕ) (x : E) :
    0 ≤ sums P J l N x ∧ sums P J l N x ≤ h x := by
  have mon : Monotone (fun n => sums P J l n x) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [sums, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (terms_nonneg hJ hl n x)
  exact ⟨Finset.sum_nonneg fun n _ => terms_nonneg hJ hl n x,
    le_of_tendsto_of_tendsto tendsto_const_nhds (lim x)
      ((eventually_ge_atTop N).mono fun _ hn => mon hn)⟩

theorem sums_succ (hi : ∀ n x, Integrable ((act P)^[n] J) (P x)) (l : ℝ)
    (N : ℕ) (x : E) :
    sums P J l (N + 1) x = J x + l⁻¹ * act P (sums P J l N) x := by
  unfold sums act
  rw [Finset.sum_range_succ', add_comm, integral_finsetSum _
    (f := terms P J l) (fun i _ => (hi i x).const_mul _), Finset.mul_sum]
  have e : terms P J l 0 x = J x := by simp [terms]
  rw [e]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [terms, Function.iterate_succ_apply', act, pow_succ', mul_assoc,
    integral_const_mul]

theorem normalized_succ (hi : ∀ n x, Integrable ((act P)^[n] J) (P x)) (l D : ℝ)
    (N : ℕ) (x : E) :
    normalize D (sums P J l (N + 1)) x =
      J x / D + l⁻¹ * act P (normalize D (sums P J l N)) x := by
  unfold normalize
  rw [sums_succ hi, add_div, mul_div_assoc, act, act, integral_div]

theorem normalized_bounds (hV : ∀ x, 0 < V x) (hJ : ∀ x, 0 ≤ J x)
    (hl : 0 < l) (hD : 0 < D) (hn : HasWeightedNorm V h D)
    (lim : ∀ x, Tendsto (fun N => sums P J l N x) atTop (𝓝 (h x))) (N : ℕ) (x : E) :
    0 ≤ normalize D (sums P J l N) x ∧
    normalize D (sums P J l N) x ≤ normalize D h x ∧ normalize D h x ≤ V x := by
  obtain ⟨lo, hi⟩ := sums_bounds hJ hl lim N x
  refine ⟨div_nonneg lo hD.le, div_le_div_of_nonneg_right hi hD.le, ?_⟩
  simpa only [one_mul] using (le_abs_self _).trans ((hn.normalize_one hD).bound hV x)

/-- Normalized recursion at the limit. Only pointwise convergence is needed
once the norm supplies the integrable majorant V. -/
theorem normalized_recursion (mJ : Measurable J) (hJ : ∀ x, 0 ≤ J x)
    (hV : ∀ x, 0 < V x) (iV : ∀ x, Integrable V (P x))
    (hi : ∀ n x, Integrable ((act P)^[n] J) (P x))
    (hl : 0 < l) (hD : 0 < D) (hn : HasWeightedNorm V h D)
    (lim : ∀ x, Tendsto (fun N => sums P J l N x) atTop (𝓝 (h x))) (x : E) :
    normalize D h x = J x / D + l⁻¹ * act P (normalize D h) x := by
  let u := fun n => normalize D (sums P J l n)
  have hu (y) : Tendsto (fun n => u n y) atTop (𝓝 (normalize D h y)) :=
    (lim y).div_const D
  have hp : Tendsto (fun n => act P (u n) x) atTop (𝓝 (act P (normalize D h) x)) := by
    apply tendsto_integral_of_dominated_convergence (F := u) V
      (fun n => ((measurable_sums mJ n).div_const D).aestronglyMeasurable) (iV x)
    · intro n
      refine ae_of_all _ fun y => ?_
      obtain ⟨lo, hi', h'⟩ := normalized_bounds hV hJ hl hD hn lim n y
      exact (Real.norm_of_nonneg lo).le.trans (hi'.trans h')
    · exact ae_of_all _ hu
  apply tendsto_nhds_unique ((hu x).comp (tendsto_add_atTop_nat 1))
  exact (tendsto_const_nhds.add (hp.const_mul l⁻¹)).congr
    (fun n => (normalized_succ hi l D n x).symm)

end Unified.Local17
