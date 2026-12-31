import Unified.Local16.HeatWindow

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {m₀ : ℝ}
open scoped ContDiff


theorem backward_regular (c : Control a) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) ≤ c.δ) :
    ∃ B, Smooth T (c.backward d) (c.backwardDt d) B := by
  have ht : (T:ℝ) < d/2 := by linarith
  obtain ⟨C,hC,hb⟩ := MildKernel.bounds ht 0
  have hk := (abs_nonneg _).trans (c.bounded 0)
  have hpos := c.duration
  have hw : Continuous c.window := continuous_iff_continuousAt.mpr fun s =>
    (c.window_deriv s).continuousAt
  have hw' : Continuous c.windowDt := by unfold windowDt phase; fun_prop
  have hv := (hw.comp (continuous_fst (Y := ℝ))).continuousOn (s := Mild.strip T)
  have hl : ContinuousOn (Function.uncurry (Mild.spaceDeriv (c.backward d))) (Mild.strip T) :=
    (hv.mul (MildKernel.continuousOn_dxx ht 0)).congr (fun p _ => c.backward_lap d p.1 p.2)
  let E := Real.exp c.K
  let R := (E + c.K * E) / c.δ
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨E*C + R*C, by positivity,fun s => contDiff_const.mul (MildKernel.smooth _ _ _),
    (hw.measurable.comp measurable_fst).mul (MildKernel.measurable _ _),
    hv.mul (MildKernel.continuousOn ht 0),?_,hl,?_,
    fun s hs x => c.backward_time (hs.2.trans_lt ht) x,?_⟩
  · exact (hv.mul (MildKernel.continuousOn_dx ht 0)).congr (fun p _ => c.backward_dx d p.1 p.2)
  · exact (((hw'.comp continuous_fst).continuousOn).mul (MildKernel.continuousOn ht 0)).sub
      (continuousOn_const.mul hl)
  · intro s hs x
    have hs' : s ∈ Icc 0 c.δ := ⟨hs.1,hs.2.trans hδ⟩
    obtain ⟨h₁,h₂,h₃⟩ := hb s hs x
    obtain ⟨hn,he,_⟩ := c.window_bounds hs'
    have hm {x : ℝ} (hx : |x| ≤ C) : |c.window s * x| ≤ E*C := by
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul he hx (abs_nonneg _) hE
    have hle : E*C ≤ E*C + R*C := le_add_of_nonneg_right (by positivity)
    rw [backward_dx,backwardDt,backward_lap]
    refine ⟨(hm h₁).trans hle,(hm h₂).trans hle,(hm h₃).trans hle,(abs_sub _ _).trans ?_⟩
    have hr : |c.windowDt s| ≤ R := by
      rw [windowDt,abs_div,abs_neg,abs_of_pos hpos,
        abs_of_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg hk hn))]
      exact div_le_div_of_nonneg_right (add_le_add
        (Real.exp_le_exp.mpr (mul_le_of_le_one_left hk (c.phase_mem hs').2))
        (mul_le_mul_of_nonneg_left he hk)) hpos.le
    rw [abs_mul,abs_mul (1/2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [mul_le_mul hr h₁ (abs_nonneg _) hR,hm h₃,mul_nonneg hE hC]

end Unified.Local16.Control
