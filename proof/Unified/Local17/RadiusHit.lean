import Unified.Local17.PositiveResolventGrowth
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-!
Review 27, spectral-radius-hit at 25b7dffd. The state space carries a
specified zero. The covering input is stated for hit events. The scale
bound on their number is C (b^(1/2))^(-n). The limit defining r is an
explicit hypothesis, separate from proving its existence.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local17

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

def nonzeroNorm (z : E) (V f : E → ℝ) : ℝ :=
  ⨆ x : {x : E // x ≠ z}, f x.val / V x.val

theorem radius_hit_of_limit {z : E} [Nonempty {x : E // x ≠ z}]
    {P : Kernel E E} {V : E → ℝ} {C D b r : ℝ}
    (mv : Measurable V) (vz : V z = 0) (hv : ∀ x, x ≠ z → 0 < V x)
    (hc : 0 < C) (hd : 0 < D) (hb : b ∈ Ioo (0 : ℝ) 1)
    (pv : ∀ x, (∫⁻ y, ENNReal.ofReal (V y) ∂P x) ≤ ENNReal.ofReal (C * V x))
    (hr : Tendsto (fun n : ℕ => nonzeroNorm z V ((act P)^[n] V) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 r))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Set Ω} (hit : 0 < μ.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → E}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ C * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, μ.real (A n i) ≤ C * (act P)^[n] V (x n i))
    (weights : ∀ n i, V (x n i) ≤ D) :
    b ^ (1/2 : ℝ) ≤ r := by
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
      (ENNReal.toReal_ofReal (mul_nonneg hc.le (v0 y)))
  have it := iterate_bound mv v0 (fun _ => le_rfl) iv hc.le step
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
  by_contra! lt
  have rp := ge_of_tendsto hr (.of_forall fun n => Real.rpow_nonneg (wn n) _)
  obtain ⟨s, hs, sl⟩ := exists_between lt
  have sp := rp.trans_lt hs
  let d := b ^ (1/2 : ℝ)
  have dp : 0 < d := Real.rpow_pos_of_pos hb.1 _
  have t : Tendsto (fun n : ℕ => C * C * D * (s/d)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg sp.le dp.le)
        ((div_lt_one dp).mpr sl)).const_mul (C * C * D)
  apply (not_le_of_gt hit)
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop (0 : ℕ), hr.eventually (gt_mem_nhds hs)] with n hn he
  have we : w n ≤ s ^ n := by
    rw [← Real.rpow_inv_natCast_pow (wn n) hn.ne']
    exact pow_le_pow_left₀ (Real.rpow_nonneg (wn n) _) he.le n
  calc
    μ.real H ≤ μ.real (⋃ i, A n i) := measureReal_mono (cover n)
    _ ≤ ∑ i, μ.real (A n i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin (N n), C * (s ^ n * D) := by
      refine Finset.sum_le_sum fun i _ => (events n i).trans ?_
      exact mul_le_mul_of_nonneg_left ((ub n _).trans
        (mul_le_mul we (weights n i) (v0 _) (pow_nonneg sp.le n))) hc.le
    _ = (N n : ℝ) * (C * (s ^ n * D)) := by simp
    _ ≤ C * d⁻¹ ^ n * (C * (s ^ n * D)) :=
      mul_le_mul_of_nonneg_right (num n) (by positivity)
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring

end Unified.Local17
