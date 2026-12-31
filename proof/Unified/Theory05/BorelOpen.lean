import Unified.Theory05.MeanWhite
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace Theory05.Walsh.Shift.Borel
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

def shell (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨n + 1, n + 2, by positivity, by linarith⟩

theorem shell_mono (x : ℝ) : Monotone fun n => shell n x := by
  apply monotone_nat_of_le_succ
  intro n
  rcases le_total (dist x 0) (shell n).rOut with h|h
  · have he : (shell n).rOut = (shell (n+1)).rIn := by
      simp only [shell,Nat.cast_add,Nat.cast_one]; ring
    rw [(shell (n+1)).one_of_mem_closedBall (Metric.mem_closedBall.mpr (h.trans_eq he))]
    exact (shell n).le_one
  rw [(shell n).zero_of_le_dist h]
  exact (shell (n+1)).nonneg

def SmoothOrder (α β : Measure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, IsTest f → (∀ x, 0 ≤ f x) →
    (∫⁻ x, ENNReal.ofReal (f x) ∂α) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂β

/-- The same monotone approximation works on the whole line before
finiteness of the mean measure is known. -/
theorem on_open {α β : Measure ℝ} (h : SmoothOrder α β)
    {U : Set ℝ} (hu : IsOpen U) : α U ≤ β U := by
  obtain ⟨g,hg,hd,hr⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  have h0 (x : ℝ) : 0 ≤ g x := (hr (mem_range_self x)).1
  let a := fun (n : ℕ) (x : ℝ) => Real.smoothTransition ((n:ℝ) * g x)
  let b := fun (n : ℕ) (x : ℝ) => shell n x * a n x
  have hs (n) : IsTest (b n) :=
    ⟨(shell n).contDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)),
      (shell n).hasCompactSupport.mul_right (f' := a n)⟩
  have hp (n x) : 0 ≤ b n x := mul_nonneg (shell n).nonneg (Real.smoothTransition.nonneg _)
  have hl (n x) : b n x ≤ 1 :=
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (shell n).le_one).trans
      (Real.smoothTransition.le_one _)
  let v := fun n x => ENNReal.ofReal (b n x)
  have hm : Monotone v := by
    intro i j hij x
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (shell_mono x hij)
      (Real.smoothTransition.monotone (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hij) (h0 x))) (Real.smoothTransition.nonneg _) (shell j).nonneg)
  have he (x : ℝ) : (⨆ n, v n x) = U.indicator (fun _ => (1:ℝ≥0∞)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_one.mpr (hl n x)) ?_
      have hgx : 0 < g x := (h0 x).lt_of_ne (show x ∈ Function.support g by rwa [hg]).symm
      obtain ⟨n,hn⟩ := exists_nat_ge (max (dist x 0) (1 / g x))
      have hb : shell n x = 1 := (shell n).one_of_mem_closedBall
        (Metric.mem_closedBall.mpr ((le_max_left _ _).trans hn |>.trans (le_add_of_nonneg_right zero_le_one)))
      have ha : a n x = 1 := Real.smoothTransition.one_of_one_le
        ((div_le_iff₀ hgx).mp ((le_max_right _ _).trans hn))
      exact le_iSup_of_le n (by simp only [v,b,hb,ha,mul_one,ENNReal.ofReal_one,le_refl])
    have hz : g x = 0 := by
      by_contra hn
      exact hx (hg ▸ (show x ∈ Function.support g from hn))
    simp [v,b,a,hz,hx]
  have hi (ν : Measure ℝ) : ν U = ⨆ n, ∫⁻ x, v n x ∂ν := by
    rw [← lintegral_iSup (f := v) (fun n => (hs n).1.continuous.measurable.ennreal_ofReal) hm]
    simp only [he,lintegral_indicator hu.measurableSet,setLIntegral_one]
  rw [hi α,hi β]
  apply iSup_mono
  intro n
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (b n) (hs n).1.continuous 1
    (fun x => by rw [Real.norm_of_nonneg (hp n x)]; exact hl n x)
  exact h f (hs n) (hp n)

theorem order {α β : Measure ℝ} [IsFiniteMeasure β] (h : SmoothOrder α β) : α ≤ β := by
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [S.measure_eq_iInf_isOpen β]
  exact le_iInf fun U => le_iInf fun hU => le_iInf fun ho =>
    (measure_mono hU).trans (on_open h ho)

end Theory05.Walsh.Shift.Borel
