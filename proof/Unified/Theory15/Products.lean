import Unified.Theory15.Observation

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {n : ℕ} {B : Set Ω}

def tensorTest (f : Fin n → State → ℝ) (z : Fin n → State) := ∏ i, f i (z i)

theorem tensor_meas {f : Fin n → State → ℝ} (mf : ∀ i, Measurable (f i)) :
    Measurable (tensorTest f) :=
  Finset.univ.measurable_fun_prod (fun i _ => (mf i).comp (measurable_pi_apply i))

theorem tensor_bound {f : Fin n → State → ℝ} {C : Fin n → ℝ}
    (bd : ∀ i x, ‖f i x‖ ≤ C i) (z : Fin n → State) :
    ‖tensorTest f z‖ ≤ ∏ i, C i := by
  unfold tensorTest
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => bd i _)

theorem tensor_integrable {f : Fin n → State → ℝ} (mf : ∀ i, Measurable (f i))
    {C : Fin n → ℝ} (bd : ∀ i x, ‖f i x‖ ≤ C i)
    (μ : Measure (Fin n → State)) [IsFiniteMeasure μ] : Integrable (tensorTest f) μ :=
  (integrable_const _).mono' (tensor_meas mf).aestronglyMeasurable (ae_of_all _ (tensor_bound bd))

theorem bounded_product_step (d : Fin (n+1) → ℝ≥0) (x : State)
    (f : Fin (n+1) → State → ℝ) (mf : ∀ i, Measurable (f i))
    {C : Fin (n+1) → ℝ} (bd : ∀ i z, ‖f i z‖ ≤ C i) :
    (∫ z, tensorTest f z ∂sampleKernel K (n+1) d x) =
      ∫ y, f 0 y * (∫ z, tensorTest (fun i : Fin n => f i.succ) z
        ∂sampleKernel K n (fun i => d i.succ) y) ∂K (d 0) x := by
  have ii := tensor_integrable mf bd (sampleKernel K (n+1) d x)
  rw [sampleKernel] at ii
  rw [sampleKernel,Kernel.integral_comp ii]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Kernel.map_apply _ (measurable_prepend n),
    integral_map_of_stronglyMeasurable (measurable_prepend n) (tensor_meas mf).stronglyMeasurable,
    Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    integral_map_of_stronglyMeasurable measurable_prodMk_left
      (show StronglyMeasurable (fun z => tensorTest f (prependState n z)) from
        ((tensor_meas mf).comp (measurable_prepend n)).stronglyMeasurable)]
  simp only [tensorTest,Fin.prod_univ_succ,prependState,Fin.cons_zero,
    Fin.cons_succ,integral_const_mul]

variable {hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {d : Fin n → ℝ≥0}

omit [∀ t, IsMarkovKernel (K t)] in
theorem StoppedSample.product (h : StoppedSample P X K hτ d)
    (f : Fin n → State → ℝ) (mf : ∀ i, Measurable (f i))
    {C : Fin n → ℝ} (bd : ∀ i z, ‖f i z‖ ≤ C i) :
    P[fun w => ∏ i, f i (sampleAfter X n d τ w i) | hτ.measurableSpace] =ᵐ[P]
      fun w => ∫ z, tensorTest f z ∂sampleKernel K n d (Shift.state τ X w) := by
  have i := (tensor_integrable mf bd (P.map (sampleAfter X n d τ))).comp_measurable h.read
  exact (h.readout (tensor_meas mf) i).2

end Unified.Theory15
