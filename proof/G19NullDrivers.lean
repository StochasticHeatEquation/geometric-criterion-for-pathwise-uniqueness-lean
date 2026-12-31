import G19MarkFlat
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}


open Local17.Absorb

theorem zero_paths (P : Measure Ω) (F : Filtration ℝ≥0 m) (α : ℝ) :
    Paths.WeakData P F α 0 0 0 := by
  have h := (emptyPaths P F α).1
  exact ⟨fun _ => measurable_const,ae_of_all _ fun _ => rfl,ae_of_all _ fun _ =>
    IsCadlag.const,fun _ => ae_of_all _ fun _ => continuous_const,measurable_const,h.leftDensity⟩

theorem zero_noise_white (W : WhiteNoise P F) (h : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    Gaussian.WeakSolution W γ 0 0 0 := by
  refine ⟨h,zero_paths P F _,?_⟩
  intro f hf
  unfold Gaussian.WeakIdentity
  intro H hp
  have e : H = 0 := by
    ext
    simp [H,Gaussian.integrand,Real.zero_rpow (show γ ≠ 0 by linarith [h.1])]
  obtain ⟨l,g⟩ := emptyLocalIntegral W hp e
  refine ⟨by simp,l,?_⟩
  filter_upwards [g] with w hw t
  have hz : Gaussian.drift (0 : Paths.Process Ω) f w = 0 := by
    ext
    simp [Gaussian.drift,Gaussian.pair]
  simp [hz,Gaussian.pair,hw]
  exact (integrable_zero _ _ _).integrableOn

theorem zero_noise_marked (D : MarkedPRM a P F) (h : 1/a.val ≤ γ ∧ γ < 1) :
    LocalWeakSolution D γ 0 0 0 := by
  refine ⟨h,zero_paths P F _,?_⟩
  intro f _
  refine ⟨by simp,0,?_,?_⟩
  · have hg := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le h.1
    have e : (fun z : Ω × Point => markField γ 0 f z.1 z.2) = 0 := by
      ext
      simp [markField,Real.zero_rpow hg.ne']
    rw [e]
    exact Compensated.zero D
  apply ae_of_all
  intro w t
  have hz : Gaussian.drift (0 : Paths.Process Ω) f w = 0 := by
    ext
    simp [Gaussian.drift,Gaussian.pair]
  simp [hz,Gaussian.pair]
  exact (integrable_zero _ _ _).integrableOn

variable {z : Paths.Field Ω}

theorem edge_coefficient {α : ℝ} (ha : 0 < α) (hg : 1/α ≤ γ) (he : u = 0 ∨ z = 0)
    (t : ℝ≥0) (w : Ω) (x : ℝ) :
    (source α γ u z t w x : ℝ) = (z t w x : ℝ)^γ := by
  have g := (one_div_pos.mpr ha).trans_le hg
  have h : (source α γ u z t w x : ℝ)^α = ((z t w x : ℝ)^γ)^α := by
    rw [source,(coefficient_exact ha hg _ _).1,
      ← Real.rpow_mul (z t w x).coe_nonneg,mul_comm γ α]
    rcases he with rfl|rfl <;> simp [Real.zero_rpow (mul_pos ha g).ne']
  have e := congrArg (fun y : ℝ => y^(α⁻¹)) h
  simpa only [Real.rpow_rpow_inv (NNReal.coe_nonneg _) ha.ne',
    Real.rpow_rpow_inv (Real.rpow_nonneg (z t w x).coe_nonneg γ) ha.ne'] using e

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.zero_paths
#print axioms SHEUnified.Group19.Triangle.zero_paths
#check @SHEUnified.Group19.Triangle.zero_noise_white
#print axioms SHEUnified.Group19.Triangle.zero_noise_white
#check @SHEUnified.Group19.Triangle.zero_noise_marked
#print axioms SHEUnified.Group19.Triangle.zero_noise_marked
#check @SHEUnified.Group19.Triangle.edge_coefficient
#print axioms SHEUnified.Group19.Triangle.edge_coefficient

