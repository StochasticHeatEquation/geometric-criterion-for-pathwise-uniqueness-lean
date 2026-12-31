import Unified.MildBasic
import SheTheorem.HeatKernel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The strip estimates require global joint measurability of the Laplacian,
although the derivative bounds and time continuity hold only on the strip.
A sequence of spatial difference quotients works at all times. -/
open MeasureTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ContDiff BoundedContinuousFunction

namespace SHEUnified.WhiteControl

theorem jointDeriv (φ : Mild.Family) (hm : Measurable (Function.uncurry φ))
    (hd : ∀ s, Differentiable ℝ (φ s)) :
    Measurable (Function.uncurry (fun s => deriv (φ s))) := by
  obtain ⟨u,_,_,hu⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  let d := fun (n : ℕ) (p : ℝ × ℝ) =>
    (u n)⁻¹ * (φ p.1 (p.2 + u n) - φ p.1 p.2)
  refine measurable_of_tendsto_metrizable (f := d) (fun n => ?_) (tendsto_pi_nhds.mpr ?_)
  · have h : Measurable (fun p : ℝ × ℝ => (p.1,p.2 + u n)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact measurable_const.mul ((hm.comp h).sub hm)
  · intro p
    exact ((hd p.1 p.2).hasDerivAt.tendsto_slope_zero_right).comp hu

theorem globalLaplacian (φ : Mild.Family) (hm : Measurable (Function.uncurry φ))
    (hs : ∀ s, ContDiff ℝ ∞ (φ s)) :
    Measurable (Function.uncurry (Mild.spaceDeriv φ)) := by
  have first : Measurable (Function.uncurry (fun s => deriv (φ s))) :=
    jointDeriv φ hm (fun s => (hs s).differentiable (by simp))
  refine jointDeriv (fun s => deriv (φ s)) first (fun s => ?_)
  have hd : ContDiff ℝ ∞ (deriv (φ s)) :=
    ((hs s).of_le (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).deriv'
  exact hd.differentiable (by simp)

theorem stripEnvelope {T : ℝ≥0} {D B : ℝ} (φ : Mild.Family)
    (hm : Measurable (Function.uncurry φ)) (hs : ∀ s, ContDiff ℝ ∞ (φ s))
    (bound : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, |φ s x| + |deriv (φ s) x| +
      |Mild.spaceDeriv φ s x| ≤ B * heatKernel (D/3) x) :
    Measurable (Function.uncurry (Mild.spaceDeriv φ)) ∧
    ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, |φ s x| + |Mild.spaceDeriv φ s x| ≤ B * heatKernel (D/3) x := by
  refine ⟨globalLaplacian φ hm hs, fun s h x => ?_⟩
  exact (add_le_add_left (le_add_of_nonneg_right (abs_nonneg _)) _).trans (bound s h x)

theorem boundedData {D K C : ℝ} {n : ℕ} {A : ℝ → ℝ} {f : Fin n → ℝ → ℝ}
    (hd : 0 < D) (hc : 0 ≤ C) (ca : Continuous A) (ha : ∀ x, |A x| ≤ K)
    (cf : ∀ i, Continuous (f i))
    (bound : ∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤
      C * heatKernel (D/3) x) :
    ∃ (a : ℝ →ᵇ ℝ) (g : Fin n → ℝ →ᵇ ℝ), (⇑a = A) ∧ ‖a‖ ≤ K ∧
      (∀ i, ⇑(g i) = f i) ∧ ∀ i, ‖g i‖ ≤ C * heatKernel (D/3) 0 := by
  have ma (x : ℝ) : ‖A x‖ ≤ K := by rw [Real.norm_eq_abs]; exact ha x
  have mf (i : Fin n) (x : ℝ) : ‖f i x‖ ≤ C * heatKernel (D/3) 0 := by
    rw [Real.norm_eq_abs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (by positivity) x) hc)
    exact (le_add_of_nonneg_right (abs_nonneg (deriv (f i) x))).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (bound i x))
  exact ⟨.ofNormedAddCommGroup A ca K ma,
    fun i => .ofNormedAddCommGroup (f i) (cf i) _ (mf i),rfl,
    BoundedContinuousFunction.norm_le_of_nonempty.mpr ma,fun _ => rfl,
    fun i => BoundedContinuousFunction.norm_le_of_nonempty.mpr (mf i)⟩

theorem absoluteError {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {A f : ℝ → ℝ}
    {r : Ω → ℝ} {c : ℝ}
    (identity : ∀ᵐ w ∂Q, Gaussian.pair (X w) f -
      Gaussian.pair μ (fun x => Real.exp (A x) * f x) = r w)
    (budget : Integrable r Q ∧ (∫ w, |r w| ∂Q) ≤ c) :
    Integrable (fun w => |Gaussian.pair (X w) f -
      Gaussian.pair μ (fun x => Real.exp (A x) * f x)|) Q ∧
    (∫ w, |Gaussian.pair (X w) f - Gaussian.pair μ (fun x => Real.exp (A x) * f x)| ∂Q) ≤ c := by
  have eq : (fun w => |Gaussian.pair (X w) f -
      Gaussian.pair μ (fun x => Real.exp (A x) * f x)|) =ᵐ[Q] fun w => |r w| :=
    identity.mono fun _ h => congrArg abs h
  exact ⟨budget.1.abs.congr eq.symm, (integral_congr_ae eq).trans_le budget.2⟩

end SHEUnified.WhiteControl
