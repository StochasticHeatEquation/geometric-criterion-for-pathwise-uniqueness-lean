import SheTheorem.WalshMaximal
import Mathlib.Probability.Independence.Integration

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEUnified.R4

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℕ m} {X H : ℕ → Ω → ℝ} {dt : ℝ}

/-- Increments on a deterministic time grid, independent of the past at
the left endpoint. These facts will follow from the Brownian law. -/
structure FreshSteps (P : Measure Ω) (G : Filtration ℕ m) (X : ℕ → Ω → ℝ) (dt : ℝ) : Prop where
  next : ∀ n, Measurable[G (n+1)] (X n)
  past : ∀ n, Indep (G n) (MeasurableSpace.comap (X n) inferInstance) P
  second : ∀ n, MemLp (X n) 2 P
  mean : ∀ n, (∫ ω, X n ω ∂P) = 0
  variance : ∀ n, (∫ ω, X n ω ^ 2 ∂P) = dt

def leftSum (H X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, H j ω * X j ω

theorem leftSum_meas (hx : FreshSteps P G X dt) (h : ∀ j, Measurable[G j] (H j))
    (n : ℕ) : Measurable[G n] (leftSum H X n) := by
  induction n with
  | zero =>
    have hz : leftSum H X 0 = fun _ => 0 := by
      funext ω
      simp [leftSum]
    rw [hz]
    exact measurable_const
  | succ n ih =>
    have h₁ := ih.mono (G.mono (Nat.le_succ n)) le_rfl
    have h₂ := (h n).mono (G.mono (Nat.le_succ n)) le_rfl
    have h₃ := hx.next n
    have he : leftSum H X (n+1) = leftSum H X n + H n * X n := by
      funext ω
      simp only [leftSum,Finset.sum_range_succ,Pi.add_apply,Pi.mul_apply]
    rw [he]
    let : MeasurableSpace Ω := G (n+1)
    exact h₁.add (h₂.mul h₃)

theorem leftSum_mem (hx : FreshSteps P G X dt) (h : ∀ j, MemLp (H j) ∞ P)
    (n : ℕ) : MemLp (leftSum H X n) 2 P := by
  exact memLp_finsetSum (f := fun j ω => H j ω * X j ω) (Finset.range n)
    (fun j _ => (h j).mul (hx.second j))

/-- The cross term also vanishes on each past event. -/
theorem leftSum_step (hx : FreshSteps P G X dt) (h : ∀ j, Measurable[G j] (H j))
    (b : ∀ j, MemLp (H j) ∞ P) (n : ℕ) {A : Set Ω} (ha : MeasurableSet[G n] A) :
    (∫ ω in A, leftSum H X (n+1) ω ^ 2 ∂P) =
      (∫ ω in A, leftSum H X n ω ^ 2 ∂P) + ∫ ω in A, (H n ω * X n ω)^2 ∂P := by
  let Z := leftSum H X n
  let D (ω : Ω) := H n ω * X n ω
  have iz : MemLp Z 2 P := leftSum_mem hx b n
  have id' : MemLp D 2 P := (b n).mul (hx.second n)
  have cm : Measurable[G n] (A.indicator (fun ω => Z ω * H n ω)) := by
    have mz : Measurable[G n] Z := leftSum_meas hx h n
    have mh := h n
    let : MeasurableSpace Ω := G n
    have mp : Measurable (fun ω => Z ω * H n ω) := mz.mul mh
    exact mp.indicator ha
  have hi : IndepFun (A.indicator (fun ω => Z ω * H n ω)) (X n) P :=
    indep_of_indep_of_le_left (hx.past n) cm.comap_le
  have hz : (∫ ω in A, Z ω * D ω ∂P) = 0 := by
    rw [← integral_indicator (G.le n _ ha)]
    refine Eq.trans (integral_congr_ae (ae_of_all P (fun ω => ?_)))
      ((hi.integral_fun_mul_eq_mul_integral (cm.mono (G.le n) le_rfl).aestronglyMeasurable
        (hx.second n).aestronglyMeasurable).trans ?_)
    · by_cases hw : ω ∈ A <;> simp [hw,D,mul_assoc]
    · rw [hx.mean,mul_zero]
  have hstep (ω : Ω) : leftSum H X (n+1) ω ^ 2 =
      (Z ω ^ 2 + D ω ^ 2) + 2 * (Z ω * D ω) := by
    simp only [Z,D,leftSum,Finset.sum_range_succ]
    ring
  simp_rw [hstep]
  have im : Integrable (fun ω => Z ω * D ω) P := iz.integrable_mul id'
  have ia : Integrable (fun ω => Z ω ^ 2 + D ω ^ 2) P :=
    iz.integrable_sq.add id'.integrable_sq
  rw [integral_add ia.integrableOn
      (im.const_mul 2).integrableOn,
    integral_add iz.integrable_sq.integrableOn id'.integrable_sq.integrableOn,
    integral_const_mul,hz,mul_zero,add_zero]

theorem leftSum_isometry (hx : FreshSteps P G X dt) (h : ∀ j, Measurable[G j] (H j))
    (b : ∀ j, MemLp (H j) ∞ P) (n : ℕ) :
    (∫ ω, leftSum H X n ω ^ 2 ∂P) =
      ∑ j ∈ Finset.range n, (∫ ω, H j ω ^ 2 ∂P) * dt := by
  induction n with
  | zero => simp [leftSum]
  | succ n ih =>
    have hs := leftSum_step hx h b n (A := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hs
    rw [hs,ih,Finset.sum_range_succ]
    have hi : IndepFun (H n) (X n) P :=
      indep_of_indep_of_le_left (hx.past n) (h n).comap_le
    have hp : Measurable (fun x : ℝ => x^2) := by fun_prop
    have eq := (hi.comp hp hp).integral_fun_mul_eq_mul_integral
      (hp.comp ((h n).mono (G.le n) le_rfl)).aestronglyMeasurable
      (hp.comp ((hx.next n).mono (G.le (n+1)) le_rfl)).aestronglyMeasurable
    simp only [Function.comp_apply,Function.comp_def,hx.variance] at eq
    simp_rw [mul_pow]
    rw [eq]

def sumAlarm (H X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j ≤ n, (1:ℝ)/64 ≤ leftSum H X j ω ^ 2}

theorem leftSum_maximal (hx : FreshSteps P G X dt) (h : ∀ j, Measurable[G j] (H j))
    (b : ∀ j, MemLp (H j) ∞ P) (n : ℕ) :
    (1/64 : ℝ≥0∞) * P (sumAlarm H X n) ≤
      ENNReal.ofReal (∫ ω, leftSum H X n ω ^ 2 ∂P) := by
  let Y (j : ℕ) (ω : Ω) := leftSum H X j ω ^ 2
  have hy : Submartingale Y G P := by
    refine submartingale_of_setIntegral_le_succ
      (fun j => ((leftSum_meas hx h j).pow_const 2).stronglyMeasurable)
      (fun j => (leftSum_mem hx b j).integrable_sq) ?_
    intro j A ha
    dsimp only [Y]
    rw [leftSum_step hx h b j ha]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  let B := {ω | (1:ℝ)/64 ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
    (fun j => Y j ω)}
  have sub : sumAlarm H X n ⊆ B := by
    rintro ω ⟨j,hj,he⟩
    exact he.trans (Finset.le_sup' (fun r => Y r ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hn : 0 ≤ Y := fun _ _ => sq_nonneg _
  refine (mul_le_mul_right (measure_mono sub) (1/64 : ℝ≥0∞)).trans ?_
  calc
    _ ≤ ENNReal.ofReal (∫ ω in B, Y n ω ∂P) := by
      simpa [B,ENNReal.smul_def] using maximal_ineq hy hn (ε := 1/64) n
    _ ≤ _ := ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hy.integrable n)
      (ae_of_all P (hn n)))

end SHEUnified.R4
