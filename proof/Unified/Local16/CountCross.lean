import Unified.Local16.DisjointCounts

/-! Disjoint predictable tests give conditionally orthogonal martingale
increments. No independence of the counts is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (w : Test a F)

theorem charge_integrable (T t : ℝ≥0) :
    Integrable (w.charge (c.kernel l u) t) (c.law D hl hu hb T) := by
  have : IsProbabilityMeasure (c.law D hl hu hb T) := c.law_probability D hl hu hb T
  exact w.section_integrable (w.weight_simple (c.kernel_pred l hu) (c.kernel_le hb)).pred.measurable
    (w.weight_bound (c.kernel_le hb)) (w.weight_support _) t _

theorem count_cross (v : Test a F) (h : ∀ z, w.k z = 0 ∨ v.k z = 0)
    {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    let Q := c.law D hl hu hb T
    let Δ := fun (k : Test a F) ω =>
      k.noise D (c.kernel l u) t ω - k.noise D (c.kernel l u) s ω
    IntegrableOn (fun ω => Δ w ω * Δ v ω) B Q ∧ (∫ ω in B, Δ w ω * Δ v ω ∂Q) = 0 := by
  intro Q Δ
  let J := w.join v h
  let H := fun (k : Test a F) ω =>
    k.charge (c.kernel l u) t ω - k.charge (c.kernel l u) s ω
  let S := fun (k : Test a F) ω => (Δ k ω)^2
  have hS (k) : IntegrableOn (S k) B Q ∧ (∫ ω in B, S k ω ∂Q) = ∫ ω in B, H k ω ∂Q :=
    c.count_second D hl hu hb k hst ht hB
  have hH (k) : IntegrableOn (H k) B Q :=
    ((c.charge_integrable D hl hu hb k T t).sub (c.charge_integrable D hl hu hb k T s)).integrableOn
  have hJ : H J = H w + H v := by
    funext ω
    simp only [H,J,Pi.add_apply,w.charge_add v h (c.kernel_pred l hu) (c.kernel_le hb)]
    ring
  have he : (fun ω => Δ w ω * Δ v ω) =ᵐ[Q.restrict B]
      (fun ω => (S J ω - (S w ω + S v ω))/2) := by
    filter_upwards [ae_restrict_of_ae ((c.law_ae D hl hu hb T).mpr
      (w.noise_add v D h (c.kernel_pred l hu) (c.kernel_le hb)))] with ω hw
    simp only [J,S,Δ,hw]
    ring
  have hi : IntegrableOn (fun ω => S w ω + S v ω) B Q := (hS w).1.add (hS v).1
  refine ⟨(((hS J).1.sub hi).div_const 2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div,integral_sub (hS J).1 hi,integral_add (hS w).1 (hS v).1,
    (hS J).2,(hS w).2,(hS v).2,hJ,integral_add' (hH w) (hH v),sub_self,zero_div]

end Unified.Local16.Control
