import Unified.L15Boundary.ExitMass

/-! A single comparison of image measures recovers the inverse
restriction, its future record, and all properties of the exit state. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
open SHEUnified.Group19.Killed (Transport)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {N : Ω → E}
    {C D : Set Ω} {r : ℝ≥0} {θ η : Ω → Ω}

/-- The two bounds supplied by the image-density identity tested on
events, with measurable extensions of the forward and inverse maps. -/
structure Swap (P : Measure Ω) (F : Filtration ℝ≥0 m) (r : ℝ≥0)
    (N : Ω → E) (C D : Set Ω) (θ η : Ω → Ω) : Prop where
  forward : Edit P F r N C θ
  image : MeasurableSet[F r] D
  map : Measurable θ
  inv : Measurable η
  restricted : ∀ S, MeasurableSet[F r] S → MeasurableSet[F r] (D ∩ η ⁻¹' S)
  left : ∀ᵐ w ∂P.restrict C, η (θ w) = w
  right : ∀ᵐ w ∂P.restrict D, θ (η w) = w
  lower : ∃ L : ℝ≥0, P.restrict D ≤ (L : ℝ≥0∞) • (P.restrict C).map θ

variable (e : Swap P F r N C D θ η)

include e in
theorem Swap.inverse_bound :
    ∃ L : ℝ≥0, (P.restrict D).map η ≤ (L : ℝ≥0∞) • P.restrict C := by
  obtain ⟨L,bound⟩ := e.lower
  have dom := Measure.map_mono bound e.inv
  have eq : (P.restrict C).map (η ∘ θ) = P.restrict C := by
    have agree : (η ∘ θ) =ᵐ[P.restrict C] id := e.left
    exact (Measure.map_congr agree).trans Measure.map_id
  rw [Measure.map_smul _ e.inv.aemeasurable,Measure.map_map e.inv e.map,eq] at dom
  exact ⟨L,dom⟩

include e in
theorem Swap.pull {p : Ω → Prop} (h : ∀ᵐ w ∂P.restrict C, p w) :
    ∀ᵐ w ∂P.restrict D, p (η w) := by
  obtain ⟨L,bound⟩ := e.inverse_bound
  exact ae_of_ae_map (p := p) e.inv.aemeasurable
    (ae_mono bound (Measure.ae_smul_measure h _))

include e in
theorem Swap.backward : Edit P F r N D η := by
  obtain ⟨L,bound⟩ := e.inverse_bound
  have transport : Transport P D η := by
    refine ⟨e.inv.aemeasurable,L,bound.trans ?_⟩
    intro S
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self S) _
  refine ⟨e.image,transport,e.restricted,?_⟩
  filter_upwards [e.pull (p := fun w => N (θ w) = N w) e.forward.future,e.right]
    with w eq back
  exact eq.symm.trans (congrArg N back)

variable {q H a K A h b : ℝ} {p n : Trial P F q H a K A h}
    {X : Paths.Process Ω} {δ : Ω → State}

/-- In particular the same physical exit difference and both constants
serve the other sign. Fourth moments and translated heat bounds can be
transported verbatim by Swap.pull. -/
theorem backward_exits (swap : Swap P F p.t N p.cut n.cut θ η)
    (time : n.t = p.t) (pos : ExitData p X θ id δ b)
    (mass : ∀ᵐ w ∂P, ∀ v : ℝ≥0, v ≤ 2-n.t →
      n.M (v+n.t) w = gapAt n.cut X n.t id η v w) :
    ExitData n X id η (δ ∘ η) b := by
  refine ⟨?_,swap.pull (p := fun w => b * h^a ≤ total (δ w) ∧ total (δ w) ≤ A * h^a)
    pos.size,mass⟩
  filter_upwards [swap.pull (p := fun w => X p.t (θ w) = X p.t w + δ w) pos.difference,
    swap.right] with w hdiff back
  change X n.t w = X n.t (η w) + δ (η w)
  rw [time]
  rw [back] at hdiff
  exact hdiff

end SHEUnified.PairFive.Restart
