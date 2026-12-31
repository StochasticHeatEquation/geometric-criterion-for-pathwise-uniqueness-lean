import Unified.Local17.RadiusHit
import Mathlib.Analysis.Subadditive

/-! Weighted growth with an arbitrary zero state. The kernel need not
preserve mass. The extended-valued drift condition implies integrability. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local17

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

def nonzeroGrowth (P : Kernel E E) (z : E) (V : E → ℝ) (n : ℕ) : ℝ :=
  nonzeroNorm z V ((act P)^[n] V)

def nonzeroRadius (P : Kernel E E) (z : E) (V : E → ℝ) : ℝ :=
  sInf ((fun n : ℕ => nonzeroGrowth P z V n ^ (n : ℝ)⁻¹) '' Ici 1)

variable {z : E} [Nonempty {x : E // x ≠ z}] {P : Kernel E E} {V : E → ℝ}
  {C : ℝ}

/-- Finite bounds, including the starting point z, and submultiplicativity.
There is no division by a growth coefficient. -/
theorem nonzeroGrowth_estimates
    (mv : Measurable V) (vz : V z = 0) (hv : ∀ x, x ≠ z → 0 < V x)
    (hc : 0 ≤ C)
    (pv : ∀ x, (∫⁻ y, ENNReal.ofReal (V y) ∂P x) ≤ ENNReal.ofReal (C * V x)) :
    (∀ n, 0 ≤ nonzeroGrowth P z V n ∧ nonzeroGrowth P z V n ≤ C ^ n ∧
      (act P)^[n] V z = 0 ∧ ∀ x, (act P)^[n] V x ≤ nonzeroGrowth P z V n * V x) ∧
      Submultiplicative (nonzeroGrowth P z V) := by
  have v0 (y) : 0 ≤ V y := by
    by_cases hy : y = z
    · rw [hy, vz]
    · exact (hv y hy).le
  have iv (y) : Integrable V (P y) :=
    (lintegral_ofReal_ne_top_iff_integrable mv.aestronglyMeasurable (ae_of_all _ v0)).mp
      ((pv y).trans_lt ENNReal.ofReal_lt_top).ne
  have step (y) : act P V y ≤ C * V y := by
    rw [act, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ v0) mv.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (pv y)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hc (v0 y)))
  have it := iterate_bound mv v0 (fun _ => le_rfl) iv hc step
  let w := fun n => nonzeroNorm z V ((act P)^[n] V)
  have wn (n) : 0 ≤ w n := Real.iSup_nonneg fun y =>
    div_nonneg ((it n).2 y.val).1.1 (v0 y.val)
  have ub (n) (y) : (act P)^[n] V y ≤ w n * V y := by
    by_cases hy : y = z
    · have e := ((it n).2 y).1.2
      rw [hy, vz, mul_zero] at e ⊢
      exact e
    have bd : BddAbove (range fun a : {a : E // a ≠ z} =>
        (act P)^[n] V a.val / V a.val) := by
      refine ⟨C ^ n, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact (div_le_iff₀ (hv _ a.property)).mpr ((it n).2 a.val).1.2
    exact (div_le_iff₀ (hv y hy)).mp (le_ciSup bd ⟨y,hy⟩)
  constructor
  · intro n
    refine ⟨wn n, ?_, ?_, ub n⟩
    · unfold nonzeroGrowth nonzeroNorm
      exact ciSup_le fun x => (div_le_iff₀ (hv _ x.property)).mpr ((it n).2 x.val).1.2
    · exact le_antisymm (by simpa only [vz, mul_zero] using ub n z) ((it n).2 z).1.1
  · intro m n
    have cmp (j : ℕ) (y : E) : (act P)^[j+n] V y ≤ w n * (act P)^[j] V y := by
      induction j generalizing y with
      | zero => simpa only [zero_add, Function.iterate_zero_apply] using ub n y
      | succ j ih =>
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
        change (∫ x, (act P)^[j+n] V x ∂P y) ≤ w n * (∫ x, (act P)^[j] V x ∂P y)
        rw [← integral_const_mul]
        exact integral_mono ((it (j+n)).2 y).2 (((it j).2 y).2.const_mul (w n)) ih
    change (⨆ x : {x : E // x ≠ z}, (act P)^[m+n] V x.val / V x.val) ≤ w m * w n
    apply ciSup_le
    intro x
    rw [div_le_iff₀ (hv _ x.property), mul_comm (w m), mul_assoc]
    exact (cmp m x.val).trans (mul_le_mul_of_nonneg_left (ub m x.val) (wn n))

/-- The infimum over positive integers is the root limit, even if some term is zero. -/
theorem nonzeroRadius_tendsto
    (mv : Measurable V) (vz : V z = 0) (hv : ∀ x, x ≠ z → 0 < V x)
    (hc : 0 ≤ C)
    (pv : ∀ x, (∫⁻ y, ENNReal.ofReal (V y) ∂P x) ≤ ENNReal.ofReal (C * V x)) :
    Tendsto (fun n : ℕ => nonzeroNorm z V ((act P)^[n] V) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (nonzeroRadius P z V)) := by
  obtain ⟨h,hsub⟩ := nonzeroGrowth_estimates mv vz hv hc pv
  exact hsub.tendsto_lim fun n => (h n).1

/-- Apply the original hit-event argument with no root-limit hypothesis.
The drift, covering, event and weight constants can be chosen independently. -/
theorem radius_hit {D b K L : ℝ}
    (mv : Measurable V) (vz : V z = 0) (hv : ∀ x, x ≠ z → 0 < V x)
    (hb : b ∈ Ioo (0 : ℝ) 1)
    (pv : ∀ x, (∫⁻ y, ENNReal.ofReal (V y) ∂P x) ≤ ENNReal.ofReal (C * V x))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Set Ω} (hit : 0 < μ.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → E}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ K * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, μ.real (A n i) ≤ L * (act P)^[n] V (x n i))
    (weights : ∀ n i, V (x n i) ≤ D) :
    b ^ (1/2 : ℝ) ≤ nonzeroRadius P z V := by
  let B := max 1 (max C (max K L))
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have cB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have kB : K ≤ B := (le_max_left K L).trans
    ((le_max_right C _).trans (le_max_right _ _))
  have lB : L ≤ B := (le_max_right K L).trans
    ((le_max_right C _).trans (le_max_right _ _))
  have v0 (y) : 0 ≤ V y := by
    by_cases hy : y = z
    · rw [hy, vz]
    · exact (hv y hy).le
  have drift (y) : (∫⁻ z', ENNReal.ofReal (V z') ∂P y) ≤ ENNReal.ofReal (B * V y) :=
    (pv y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right cB (v0 y)))
  have hnn (n : ℕ) (y : E) : 0 ≤ (act P)^[n] V y := by
    induction n generalizing y with
    | zero => exact v0 _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact integral_nonneg ih
  refine radius_hit_of_limit (A := A) (x := x) mv vz hv bp
    (zero_lt_one.trans_le (le_max_left 1 D)) hb drift
    (nonzeroRadius_tendsto mv vz hv bp.le drift) hit cover ?_ ?_ ?_
  · exact fun n => (num n).trans (mul_le_mul_of_nonneg_right kB
      (pow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hb.1.le _)) _))
  · exact fun n i => (events n i).trans (mul_le_mul_of_nonneg_right lB (hnn n _))
  · exact fun n i => (weights n i).trans (le_max_right 1 D)

end Unified.Local17

#check Unified.Local17.nonzeroGrowth_estimates
#print axioms Unified.Local17.nonzeroGrowth_estimates
#check Unified.Local17.nonzeroRadius_tendsto
#print axioms Unified.Local17.nonzeroRadius_tendsto
#check Unified.Local17.radius_hit
#print axioms Unified.Local17.radius_hit
