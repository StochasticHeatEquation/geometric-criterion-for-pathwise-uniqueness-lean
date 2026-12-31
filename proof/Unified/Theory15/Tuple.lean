import Unified.ResolveSemigroup
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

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

/-- The first gap is measured from the stop, all subsequent gaps from
the previous observation. Empty samples have one possible value. -/
def prependState (n : ℕ) (z : State × (Fin n → State)) : Fin (n+1) → State :=
  Fin.cons z.1 z.2

theorem measurable_prepend (n : ℕ) : Measurable (prependState n) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simpa only [prependState,Fin.cons_zero] using
      (measurable_fst : Measurable (Prod.fst : State × (Fin n → State) → State))
  | succ i =>
    simp only [prependState,Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

def sampleAfter (X : Paths.Process Ω) :
    (n : ℕ) → (Fin n → ℝ≥0) → (Ω → ℝ≥0) → Ω → (Fin n → State)
  | 0, _, _, _ => Fin.elim0
  | n+1, d, τ, w => prependState n (path τ X (d 0) w,
      sampleAfter X n (fun i => d i.succ) (fun a => τ a + d 0) w)

def sampleKernel (K : ℝ≥0 → Kernel State State) :
    (n : ℕ) → (Fin n → ℝ≥0) → Kernel State (Fin n → State)
  | 0, _ => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | n+1, d => ((Kernel.id ×ₖ sampleKernel K n (fun i => d i.succ)).map
      (prependState n)) ∘ₖ K (d 0)

instance sample_markov (K : ℝ≥0 → Kernel State State) [∀ t, IsMarkovKernel (K t)]
    (n : ℕ) (d : Fin n → ℝ≥0) : IsMarkovKernel (sampleKernel K n d) := by
  induction n with
  | zero => rw [sampleKernel]; infer_instance
  | succ n ih =>
    rw [sampleKernel]
    let L := sampleKernel K n (fun i => d i.succ)
    have : IsMarkovKernel L := ih _
    have : IsMarkovKernel ((Kernel.id ×ₖ L).map (prependState n)) :=
      Kernel.IsMarkovKernel.map _ (measurable_prepend n)
    infer_instance

/-- Integrate the first observation and keep it as an argument of the
joint test. Deterministic tests of the tail are allowed to depend on it. -/
theorem sample_lintegral (d : Fin (n+1) → ℝ≥0) (x : State)
    {f : (Fin (n+1) → State) → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z, f z ∂sampleKernel K (n+1) d x) =
      ∫⁻ y, ∫⁻ z, f (prependState n (y,z)) ∂sampleKernel K n (fun i => d i.succ) y
        ∂K (d 0) x := by
  rw [sampleKernel,Kernel.lintegral_comp _ _ _ mf]
  refine lintegral_congr fun y => ?_
  rw [Kernel.map_apply _ (measurable_prepend n),lintegral_map mf (measurable_prepend n)]
  exact Kernel.lintegral_id_prod (mf.comp (measurable_prepend n)) _ y

theorem product_readout (d : Fin (n+1) → ℝ≥0) (x : State)
    (f : Fin (n+1) → State → ℝ≥0∞) (mf : ∀ i, Measurable (f i)) :
    (∫⁻ z, ∏ i, f i (z i) ∂sampleKernel K (n+1) d x) =
      ∫⁻ y, f 0 y * (∫⁻ z, ∏ i : Fin n, f i.succ (z i)
        ∂sampleKernel K n (fun i => d i.succ) y) ∂K (d 0) x := by
  have mp : Measurable (fun z : Fin (n+1) → State => ∏ i, f i (z i)) :=
    Finset.univ.measurable_fun_prod (fun i _ => (mf i).comp (measurable_pi_apply i))
  rw [sample_lintegral d x mp]
  refine lintegral_congr fun y => ?_
  simp only [Fin.prod_univ_succ,prependState,Fin.cons_zero,Fin.cons_succ]
  exact lintegral_const_mul _
    (Finset.univ.measurable_fun_prod (fun i _ => (mf i.succ).comp (measurable_pi_apply i)))

end Unified.Theory15
