import Unified.Local17.LimitEigen

/-!
Dyadic passage to the input of 24c8b2aa UnitWeights.halfFromEigen.
The manuscript's discrete step may be b = 2^(-m) with m > 4.  The original
eigenfunction need not be an eigenfunction at 1/2.  Sum its first m dyadic
images with the appropriate factors.  This does not require eigenvalue
simplicity or a continuous-scale eigenrelation.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

noncomputable section
namespace Unified.Local17

variable {E : Type*} [MeasurableSpace E]

/-- Same integral as ZoomTransition.unitQ, parametrized by the focus map to
avoid importing the independent geometry package. -/
def readQ (K : ℝ≥0 → Kernel E E) (focus : ℝ → ℝ → ℝ → E → E) (k b : ℝ)
    (Φ : E → ℝ) (x : E) : ℝ :=
  ∫ y, Φ (focus b k 0 y) ∂K (1 - b).toNNReal x

def dyadicSum (Q : ℝ → (E → ℝ) → E → ℝ) (Φ : E → ℝ) (d : ℝ) (m : ℕ) (x : E) :=
  ∑ i ∈ Finset.range m, d⁻¹ ^ i * Q ((1/2 : ℝ) ^ i) Φ x

private theorem rotate_sum {a : ℕ → ℝ} {m : ℕ} (wrap : a m = a 0) :
    ∑ i ∈ Finset.range m, a (i+1) = ∑ i ∈ Finset.range m, a i := by
  refine add_right_cancel (b := a 0) ?_
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, wrap]

variable {K : ℝ≥0 → Kernel E E} {focus : ℝ → ℝ → ℝ → E → E} {k d ρ : ℝ}
    {Φ : E → ℝ} {m : ℕ}

theorem dyadic_half_eigen (hd : 0 < d)
    (idQ : ∀ x, readQ K focus k 1 Φ x = Φ x)
    (comp : ∀ i < m, ∀ x, readQ K focus k (1/2)
        (readQ K focus k ((1/2 : ℝ) ^ i) Φ) x =
      readQ K focus k ((1/2 : ℝ) ^ (i+1)) Φ x)
    (hi : ∀ i < m, ∀ x, Integrable
      (fun y => readQ K focus k ((1/2 : ℝ) ^ i) Φ (focus (1/2) k 0 y))
      (K (1 - 1/2 : ℝ).toNNReal x))
    (eig : ∀ x, readQ K focus k ((1/2 : ℝ) ^ m) Φ x = d ^ m * Φ x) (x : E) :
    readQ K focus k (1/2) (dyadicSum (readQ K focus k) Φ d m) x =
      d * dyadicSum (readQ K focus k) Φ d m x := by
  let a (i : ℕ) := d⁻¹ ^ i * readQ K focus k ((1/2 : ℝ) ^ i) Φ x
  have wrap : a m = a 0 := by
    dsimp only [a]
    rw [eig, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero m hd.ne'), pow_zero,
      one_mul, pow_zero, idQ]
  let F (i : ℕ) (y : E) :=
    d⁻¹ ^ i * readQ K focus k ((1/2 : ℝ) ^ i) Φ (focus (1/2) k 0 y)
  change (∫ y, ∑ i ∈ Finset.range m, F i y ∂K (1 - 1/2 : ℝ).toNNReal x) =
    d * ∑ i ∈ Finset.range m, a i
  rw [integral_finsetSum _ (f := F) (fun i h => (hi i (Finset.mem_range.mp h) x).const_mul _),
    ← rotate_sum wrap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i h
  unfold F
  rw [integral_const_mul]
  change d⁻¹ ^ i * readQ K focus k (1/2) (readQ K focus k ((1/2 : ℝ) ^ i) Φ) x =
    d * (d⁻¹ ^ (i+1) * readQ K focus k ((1/2 : ℝ) ^ (i+1)) Φ x)
  rw [comp i (Finset.mem_range.mp h), pow_succ' d⁻¹, mul_assoc, mul_inv_cancel_left₀ hd.ne']

/-- Specialization to the paper's r = (2^(-m))^ρ. Composition is needed
only for Φ, precisely as in UnitOperator.unitAction. -/
theorem half_scale_eigen (ρ : ℝ)
    (idQ : ∀ x, readQ K focus k 1 Φ x = Φ x)
    (comp : ∀ x b c, b ∈ Ioc (0 : ℝ) 1 → c ∈ Ioc (0 : ℝ) 1 →
      readQ K focus k b (readQ K focus k c Φ) x = readQ K focus k (b*c) Φ x)
    (hi : ∀ i < m, ∀ x, Integrable
      (fun y => readQ K focus k ((1/2 : ℝ) ^ i) Φ (focus (1/2) k 0 y))
      (K (1 - 1/2 : ℝ).toNNReal x))
    (eig : ∀ x, readQ K focus k ((1/2 : ℝ) ^ m) Φ x =
      ((1/2 : ℝ) ^ m) ^ ρ * Φ x) (x : E) :
    readQ K focus k (1/2) (dyadicSum (readQ K focus k) Φ ((1/2 : ℝ) ^ ρ) m) x =
      (1/2 : ℝ) ^ ρ * dyadicSum (readQ K focus k) Φ ((1/2 : ℝ) ^ ρ) m x := by
  refine dyadic_half_eigen (by positivity) idQ ?_ hi ?_ x
  · intro i _ y
    rw [comp y _ _ (by constructor <;> norm_num)
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩, pow_succ']
  · intro y
    rw [eig, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      mul_comm (m : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1/2)]

theorem dyadic_dominates (hm : 0 < m) (hd : 0 < d)
    (idQ : ∀ x, readQ K focus k 1 Φ x = Φ x) (hp : ∀ x, 0 ≤ Φ x) (x : E) :
    Φ x ≤ dyadicSum (readQ K focus k) Φ d m x := by
  unfold dyadicSum
  have b (i : ℕ) : 0 ≤ d⁻¹ ^ i * readQ K focus k ((1/2 : ℝ) ^ i) Φ x :=
    mul_nonneg (by positivity) (integral_nonneg fun y => hp _)
  simpa only [pow_zero, one_mul, idQ] using
    (Finset.single_le_sum (f := fun i => d⁻¹ ^ i * readQ K focus k ((1/2 : ℝ) ^ i) Φ x)
      (fun i _ => b i) (Finset.mem_range.mpr hm))

end Unified.Local17
