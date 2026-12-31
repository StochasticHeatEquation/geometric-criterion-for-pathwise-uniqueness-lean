import Unified.Local16.Mass
import Unified.BridgeField

/-! Recover the constant-test identity of a bounded-support regularization
from the original weak equation. Eventually the spatial cutoff is identically
one on the coefficient support, so no stochastic limit hypothesis is needed. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Gaussian Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

omit m in
theorem drift_limit {ω : Ω} (hx : IsCadlag (fun t => X t ω)) (T : ℝ≥0) :
    Tendsto (fun n => ∫ s in Ioc (0:ℝ) T, drift X (Clock.test n) ω s) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := Clock.below_some_level hx T
  obtain ⟨C,hC,h⟩ := Clock.test_second_bound
  have ht := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul C).mul_const
    (L : ℝ)
  have he := ht.mul_const (volume.real (Ioc (0:ℝ) T))
  simp only [one_div, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at he
  refine squeeze_zero_norm (fun n => ?_) he
  rw [inv_pow, ← div_eq_mul_inv]
  apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
  intro s hs
  have hs' : s.toNNReal ∈ Icc 0 T :=
    ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  exact (Clock.pairing_bound (h n) (X s.toNNReal ω)).trans
    (mul_le_mul_of_nonneg_left (hL _ hs').le (by positivity))

omit m in
theorem shifted_test_eventually (hA : Bornology.IsBounded A)
    (ξ γ : ℝ) (u : Paths.Field Ω) :
    ∀ᶠ n in atTop, markTest (shifted A ξ γ) u (Clock.test n) =
      markTest (shifted A ξ γ) u (fun _ => 1) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hA
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop R)] with n hn
  funext z
  by_cases h : z.2.2.1 ∈ A
  · have hy : |z.2.2.1| ≤ (n:ℝ) := (hR _ h).trans hn
    simp only [markTest, testField, Clock.test_core hy]
  · simp [markTest, testField, shifted, h]

def massNoise (X : Paths.Process Ω) (μ : FiniteMeasure ℝ) (t : ℝ≥0) (ω : Ω) :=
  ((X t ω).mass : ℝ) - (μ.mass : ℝ)

theorem constant_equation [F.IsComplete P] (hA : Bornology.IsBounded A)
    (h : JumpEquation D (shifted A ξ γ) μ X u) :
    Compensated D (markTest (shifted A ξ γ) u (fun _ => 1)) (massNoise X μ) := by
  choose I hi hd using fun n => h.equation _ (Clock.test_smooth n)
  have he := shifted_test_eventually hA ξ γ u
  obtain ⟨n,hn⟩ := he.exists
  have hi' : Compensated D (markTest (shifted A ξ γ) u (fun _ => 1)) (I n) := hn ▸ hi n
  have hu (j : ℕ) : ∀ᵐ ω ∂P, markTest (shifted A ξ γ) u (Clock.test j) =
      markTest (shifted A ξ γ) u (fun _ => 1) → ∀ t, I j t ω = I n t ω := by
    by_cases he' : markTest (shifted A ξ γ) u (Clock.test j) =
        markTest (shifted A ξ γ) u (fun _ => 1)
    · have hj : Compensated D (markTest (shifted A ξ γ) u (fun _ => 1)) (I j) := he' ▸ hi j
      exact (hj.unique hi').mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ heq => (he' heq).elim
  have hpath : ∀ᵐ ω ∂P, ∀ t, massNoise X μ t ω = I n t ω := by
    filter_upwards [h.paths.cadlag, ae_all_iff.mpr hd, ae_all_iff.mpr hu] with ω hx hw hv
    intro t
    have hl := ((pair_limit μ).add ((drift_limit hx t).const_mul (1/2 : ℝ))).add
      (tendsto_const_nhds (x := I n t ω))
    rw [mul_zero, add_zero] at hl
    apply sub_eq_iff_eq_add'.mpr
    refine tendsto_nhds_unique_of_eventuallyEq (pair_limit (X t ω)) hl ?_
    filter_upwards [he] with j hj
    exact ((hw j).2 t).2.2.2.trans (congrArg (_ + ·) (hv j hj t))
  obtain ⟨g,v,hg,hm,hv,ho,L,J,hc,hl,hj⟩ := hi'
  exact ⟨g,v,hg,hm,hv,ho,L,J,hc,hl,(hpath.and hj).mono fun _ hω t =>
    (hω.1 t).trans (hω.2 t)⟩

end Unified.Local16
