import Unified.Theory10.BoundClass
import Unified.Theory10.StateDensity

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian

structure RegularRead (r : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ {φ ψ}, BTest φ → BTest ψ → r (φ + ψ) = r φ + r ψ
  mul : ∀ {φ}, BTest φ → ∀ b : ℝ, r (fun x => b * φ x) = b * r φ
  limit : ∀ {f g B}, BP f g B → Tendsto (fun n => r (f n)) atTop (𝓝 (r g))

variable {r t : (ℝ → ℝ) → ℝ}

theorem RegularRead.plus (h : RegularRead r) (k : RegularRead t) :
    RegularRead (fun φ => r φ + t φ) where
  add hf hg := by rw [h.add hf hg,k.add hf hg]; ring
  mul hf b := by rw [h.mul hf b,k.mul hf b]; ring
  limit hf := (h.limit hf).add (k.limit hf)

theorem RegularRead.times (h : RegularRead r) (b : ℝ) :
    RegularRead (fun φ => b * r φ) where
  add hf hg := by rw [h.add hf hg]; ring
  mul hf z := by rw [h.mul hf z]; ring
  limit hf := (h.limit hf).const_mul _

theorem eval_regular (x : ℝ) : RegularRead (fun φ => φ x) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun h => h.lim x⟩

theorem zero_regular : RegularRead (fun _ => 0) := by
  simpa only [zero_mul] using (eval_regular 0).times 0

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {K : (ℝ → ℝ) → α → ℝ}

structure RegularKernel (K : (ℝ → ℝ) → α → ℝ) : Prop where
  row : ∀ p, RegularRead (fun φ => K φ p)
  meas : ∀ {φ : ℝ → ℝ}, Measurable φ → Measurable (K φ)
  bound : ∀ {φ : ℝ → ℝ} {B : ℝ}, (∀ x, ‖φ x‖ ≤ B) → ∀ p, ‖K φ p‖ ≤ B

theorem RegularKernel.comp (h : RegularKernel K) {p : β → α} (hp : Measurable p) :
    RegularKernel (fun φ x => K φ (p x)) :=
  ⟨fun x => h.row (p x),fun hf => (h.meas hf).comp hp,fun hb x => h.bound hb (p x)⟩

theorem RegularKernel.integral (h : RegularKernel K) {μ : Measure α} {w : α → ℝ}
    (hw : Integrable w μ) : RegularRead (fun φ => ∫ p, w p * K φ p ∂μ) := by
  have hi {φ} (hf : BTest φ) : Integrable (fun p => w p * K φ p) μ := by
    obtain ⟨hm,B,hb⟩ := hf
    exact hw.mul_bdd (h.meas hm).aestronglyMeasurable (ae_of_all _ (h.bound hb))
  constructor
  · intro φ ψ hf hg
    rw [← integral_add (hi hf) (hi hg)]
    apply integral_congr_ae
    filter_upwards with p
    rw [(h.row p).add hf hg,mul_add]
  · intro φ hf b
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [(h.row p).mul hf b]
    ring
  intro f g B hb
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ * B)
    (fun n => (hi ⟨hb.meas n,B,hb.bound n⟩).aestronglyMeasurable)
    (hw.norm.mul_const B) ?_ (ae_of_all _ fun x => ((h.row x).limit hb).const_mul _)
  intro n
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.bound (hb.bound n) p) (norm_nonneg _)

theorem RegularKernel.avg (h : RegularKernel K) (μ : Measure α) [IsFiniteMeasure μ] :
    RegularRead (fun φ => ∫ x, K φ x ∂μ) := by
  simpa only [one_mul] using h.integral (integrable_const (μ := μ) (1 : ℝ))

theorem regular_integral (μ : Measure ℝ) [IsFiniteMeasure μ] :
    RegularRead (fun φ => ∫ x, φ x ∂μ) :=
  RegularKernel.avg (K := fun φ => φ) ⟨eval_regular,fun h => h,fun h => h⟩ μ

theorem Window.regular (V : Window) (W : Measure Traj) [IsProbabilityMeasure W] (S : ℝ≥0) :
    RegularKernel (V.test W S) := by
  refine ⟨fun p => ?_,fun hf => V.test_meas W S hf,fun hb => V.test_bound W S hb⟩
  by_cases he : p.1 = S
  · by_cases hx : p.2 ∈ V.V
    · simp only [Window.test,he,ite_true,indicator_of_mem hx]
      exact eval_regular _
    simp only [Window.test,he,ite_true,indicator_of_notMem hx]
    exact zero_regular
  simp only [Window.test,ite_eq_right he]
  by_cases ht : p.1 < S
  · simp only [ht,ite_true]
    exact regular_integral _
  simp only [ite_eq_right ht]
  exact zero_regular

end Unified.Theory10
