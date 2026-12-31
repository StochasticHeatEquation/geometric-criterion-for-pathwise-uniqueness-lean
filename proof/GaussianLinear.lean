import OriginalLocal
import Unified.Theory12.FreeRows

/-! At fixed deterministic start, the driving multiplier may depend on the
full predictable past and on the integration point y. Both reads are
taken against exactly the same white noise. No convergence rate or uniform
moment of the approximations occurs in the hypotheses. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {T B : ℝ} {c Y : ℝ × Ω × ℝ → ℝ} {X : ℕ → ℝ × Ω × ℝ → ℝ}

/-- c includes the normalization of the noise. -/
def LineReads (W : WhiteNoise P F) (μ : Measure ℝ) (T : ℝ)
    (c Y : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    Reads W (fun ω => row Y p ω - lineStart μ p)
      (fun z => freeImpulse T z.1 z.2.2 p * (c z * Y z))

def GridReads (W : WhiteNoise P F) (μ : Measure ℝ) (T : ℝ) (n : ℕ)
    (c X : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    Reads W (fun ω => row X p ω - startValue n μ p.1 p.2)
      (fun z => gridImpulse n T z.1 z.2.2 p * (c z * X z))

theorem linear_comparison {n : ℕ} (hn : 0 < n) {Z : ℝ × Ω × ℝ → ℝ}
    (hl : LineReads W μ T c Y) (hg : GridReads W μ T n c Z) :
    comparison W μ T n (c * Y) (Z-Y) (c * Z - c * Y) := by
  filter_upwards [hl,hg] with p hp hq
  intro ht
  refine reads_congr (reads_sub (hq ht) (hp ht))
    (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
  · simp only [row,Pi.sub_apply,← seed_sub hn ht]
    ring
  · simp only [Pi.sub_apply, Pi.mul_apply, ← impulse_difference]
    ring

theorem linear_grid_limit (ht : 0 < T)
    (mc : Measurable c) (bc : ∀ z, |c z| ≤ B)
    (my : Measurable Y) (cy : confined T Y) (iy : MemLp (c * Y) 2 (planeNoise P))
    (mx : ∀ n, Measurable (X n)) (cx : ∀ n, confined T (X n))
    (ix : ∀ n, MemLp (c * X n) 2 (planeNoise P))
    (hl : LineReads W μ T c Y) (hg : ∀ n, GridReads W μ T (n+2) c (X n)) :
    (∀ n, MemLp (X n - Y) 2 (planeNoise P)) ∧
    Tendsto (fun n => ∫ z, (X n z - Y z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  have cf (n) : confined T (X n - Y) := fun z hz => by
    simp only [Pi.sub_apply,cx n z hz,cy z hz,sub_zero]
  have cr (n) : confined T (c * X n - c * Y) := fun z hz => by
    simp only [Pi.sub_apply,Pi.mul_apply,cx n z hz,cy z hz,mul_zero,sub_zero]
  have mf (n) : Measurable (X n - Y) := (mx n).sub my
  have mr (n) : Measurable (c * X n - c * Y) := (mc.mul (mx n)).sub (mc.mul my)
  have cc (n) := linear_comparison (Nat.succ_pos (n+1)) hl (hg n)
  refine ⟨fun n => comparison_L2 (Nat.succ_pos (n+1)) ht (mc.mul my) iy (cf n) (mf n)
    (mr n) (cr n) ((ix n).sub iy) (cc n), ?_⟩
  refine comparison_limit (L := B^2) ht (mc.mul my) iy cf mf mr cr
    (fun n => (ix n).sub iy) cc ?_
  intro n z
  simp only [Pi.mul_apply,Pi.sub_apply,← mul_sub,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((bc z).trans (le_abs_self B))) (sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem positive_energy_limit (my : Measurable Y)
    (ix : ∀ n, MemLp (X n - Y) 2 (planeNoise P))
    (px : ∀ n, ∀ᵐ z ∂planeNoise P, 0 ≤ X n z)
    (hl : Tendsto (fun n => ∫ z, (X n z - Y z)^2 ∂planeNoise P) atTop (𝓝 0)) :
    ∀ᵐ z ∂planeNoise P, 0 ≤ Y z := by
  let g (z) := (max (-Y z) 0)^2
  have hm : Measurable g := (my.neg.max measurable_const).pow_const (2:ℕ)
  have hn (z) : 0 ≤ g z := sq_nonneg _
  have hb (n) : ∀ᵐ z ∂planeNoise P, g z ≤ (X n z - Y z)^2 := by
    filter_upwards [px n] with z hz
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((by linarith : -Y z ≤ X n z - Y z).trans (le_abs_self _)) (abs_nonneg _)
  have hi : Integrable g (planeNoise P) := by
    refine (ix 0).integrable_sq.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb 0] with z hz
    rw [Real.norm_of_nonneg (hn _)]
    exact hz
  have hl' : (∫ z, g z ∂planeNoise P) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n =>
      integral_mono_ae hi (ix n).integrable_sq (hb n))
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi).mp
    (le_antisymm hl' (integral_nonneg hn))
  filter_upwards [he] with z hz
  change (max (-Y z) 0)^2 = 0 at hz
  have h := sq_eq_zero_iff.mp hz
  exact neg_nonpos.mp ((le_max_left _ _).trans h.le)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.linear_comparison
#print axioms Unified.Theory12.DC30.linear_comparison
#check Unified.Theory12.DC30.linear_grid_limit
#print axioms Unified.Theory12.DC30.linear_grid_limit
#check Unified.Theory12.DC30.positive_energy_limit
#print axioms Unified.Theory12.DC30.positive_energy_limit
