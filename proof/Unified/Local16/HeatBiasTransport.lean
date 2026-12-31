import Unified.Local16.HeatSource

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

def rate (c : Control a) := c.K / c.δ

theorem rate_nn (c : Control a) : 0 ≤ c.rate :=
  div_nonneg ((abs_nonneg _).trans (c.bounded 0)) c.duration.le

theorem decay_rate (c : Control a) (s : ℝ≥0) :
    c.decay s = Real.exp (-c.rate * (s:ℝ)) := by
  unfold decay rate
  congr 1
  ring

theorem factor_eq (c : Control a) (q : Plane) : factor c.rate q = c.decay q.1.toNNReal := by
  rw [decay_rate,Real.coe_toNNReal',factor,max_comm]

omit m in
theorem kernel_rep (c : Control a) (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) (q p : Plane) :
    Volterra.kernel T p q * c.forcing T u ω q =
      pulse T q.1.toNNReal q.2 p * c.forcing T u ω q := by
  by_cases h : q.1 ∈ Ioc (0:ℝ) T
  · unfold Volterra.kernel convolutionKernel pulse
    rw [Real.coe_toNNReal _ h.1.le,← neg_sub q.2 p.2,heatKernel_neg]
    split_ifs <;> first | rfl | grind
  · simp [forcing,h]

theorem transport_drift (c : Control a) (hu : Paths.PredictableField F.predictable u)
    (hT : (T:ℝ) ≤ 1) (ω : Ω) :
    ⇑(transport hT c.rate_nn (c.heatDrift T u T ω)) =ᵐ[volume] fun p =>
      ∫ q : Plane, Volterra.kernel T p q * (factor c.rate q * c.forcing T u ω q) := by
  let R := transport hT c.rate_nn
  let X := fun q : Plane => c.forcing T u ω q • atom T q.1.toNNReal q.2
  let V := fun z : Plane × Plane =>
    Volterra.kernel T z.2 z.1 * (factor c.rate z.1 * c.forcing T u ω z.1)
  obtain ⟨hi,he⟩ := c.forcing_formula hu T ω
  rw [he,← R.integral_comp_comm hi]
  have hm : Measurable V := by
    have hf : Measurable (factor c.rate) := by unfold factor; fun_prop
    exact ((Volterra.meas T).comp measurable_swap).mul
      ((hf.mul (c.forcing_meas hu T ω)).comp measurable_fst)
  have hv (q : Plane) : (fun p => V (q,p)) =ᵐ[volume] R (X q) := by
    have hR : R (X q) =
        (c.forcing T u ω q * c.decay q.1.toNNReal) • atom T q.1.toNNReal q.2 := by
      unfold X
      rw [map_smul]
      simp only [R,transport_atom,decay_rate,smul_smul]
    rw [hR]
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [atom_ae T q.1.toNNReal q.2] with p hp
    change atom T q.1.toNNReal q.2 p = pulse T q.1.toNNReal q.2 p at hp
    simp only [V,Pi.smul_apply,smul_eq_mul,hp,factor_eq]
    linear_combination c.decay q.1.toNNReal * c.kernel_rep T u ω q p
  exact (Parametric.integral_ae (R.integrable_comp hi) hm hv).symm

end Unified.Local16.Control
