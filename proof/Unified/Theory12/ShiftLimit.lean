import Unified.Theory12.HeatShift

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem later_cross (δ T s y b : ℝ) (p : ℝ × ℝ) :
    0 ≤ laterImpulse δ T s y p * b * (freeImpulse T s y p * b) := by
  rw [mul_mul_mul_comm]
  have hn := later_nonneg δ T s y p
  exact mul_nonneg (mul_nonneg hn.1 hn.2) (mul_self_nonneg b)

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {T : ℝ} {s y b : α → ℝ}

omit [SFinite ν] in
theorem mass_product (f : α × ℝ × ℝ → ℝ) (F : ℕ → α × ℝ × ℝ → ℝ)
    (hi : MemLp f 2 (ν.prod volume)) (hj : ∀ n, MemLp (F n) 2 (ν.prod volume))
    (hc : ∀ n p, 0 ≤ F n p * f p)
    (hl : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (f p)))
    (ht : ∀ n, (∫ p, F n p ^ 2 ∂ν.prod volume) ≤ ∫ p, f p ^ 2 ∂ν.prod volume) :
    Tendsto (fun n => ∫ p, (F n p - f p)^2 ∂ν.prod volume) atTop (𝓝 0) :=
  square_mass (μ := ν.prod (volume : Measure (ℝ × ℝ))) (f := f) (F := F) hi hj hc hl ht

theorem shift_core (f : α → ℝ × ℝ → ℝ) (F : ℕ → α → ℝ × ℝ → ℝ)
    (hm : Measurable (Function.uncurry f))
    (hi : Integrable (fun p => (f p.1 p.2)^2) (ν.prod volume))
    (ha : ∀ n, MemLp (Function.uncurry (F n)) 2 (ν.prod volume))
    (hc : ∀ n z p, 0 ≤ F n z p * f z p)
    (hl : ∀ z p, Tendsto (fun n => F n z p) atTop (𝓝 (f z p)))
    (ht : ∀ n, (∫ p, (F n p.1 p.2)^2 ∂ν.prod volume) ≤ ∫ p, (f p.1 p.2)^2 ∂ν.prod volume) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun n => ∫ z, (F (r n) z p - f z p)^2 ∂ν) atTop (𝓝 0) := by
  have hf : MemLp (Function.uncurry f) 2 (ν.prod volume) := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    exact hi
  have he := mass_product (ν := ν) (Function.uncurry f) (fun n => Function.uncurry (F n))
    hf ha (fun n p => hc n p.1 p.2) (fun p => hl p.1 p.2) ht
  exact square_sections (ν := ν) (f := Function.uncurry f) (F := fun n => Function.uncurry (F n))
    hf ha he

theorem later_subseq {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0))
    (hT : 0 < T) (hs : Measurable s) (hy : Measurable y)
    (hb : Measurable b) (hi : MemLp b 2 ν) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ p : ℝ × ℝ ∂volume,
      Tendsto (fun n => ∫ z, (laterImpulse (δ (r n)) T (s z) (y z) p * b z -
        freeImpulse T (s z) (y z) p * b z)^2 ∂ν) atTop (𝓝 0) := by
  have ha := free_rows hT hs hy hb hi
  exact shift_core (ν := ν) (fun z p => freeImpulse T (s z) (y z) p * b z)
    (fun n z p => laterImpulse (δ n) T (s z) (y z) p * b z) ha.1 ha.2
    (fun n => (later_square hT hs hy hb hi (δ n)).1)
    (fun n z p => later_cross (δ n) T (s z) (y z) (b z) p)
    (fun z p => (later_limit hd hl T (s z) (y z) p).mul_const (b z))
    (fun n => (later_square hT hs hy hb hi (δ n)).2)

end Unified.Theory12
