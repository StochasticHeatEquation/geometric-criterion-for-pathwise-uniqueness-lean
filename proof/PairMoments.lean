import CutoffMoments
import GridMeans

/-! The same finite state space on the two sides. An occupation estimate
can be supplied as integrability of individual coordinates in product
measure, or obtained from the original uniform expected total mass bound.
No second moment of the dual or mixed occupancy is needed here. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → State} {D : Finset ℤ} {v l ξ γ α : ℝ}

structure Occupied (P : Measure Ω) (D : Finset ℤ) (v : ℝ) (X : ℝ → Ω → State) : Prop where
  joint : Measurable (Function.uncurry X)
  fixed : ∀ s ∈ Icc 0 v, ∀ i ∈ D, Integrable (fun ω => X s ω i) P
  total : ∀ i ∈ D, Integrable (fun z : ℝ × Ω => X z.1 z.2 i) ((slab 0 v).prod P)

omit [IsProbabilityMeasure P] in
theorem occupied_of_mean (h : Law P D v X) (hj : Measurable (Function.uncurry X))
    (hi : ∀ s ∈ Icc 0 v, ∀ i ∈ D, Integrable (fun ω => X s ω i) P)
    (hu : ∀ i ∈ D, Integrable (fun s => ∫ ω, X s ω i ∂P) (slab 0 v)) [SFinite P] :
    Occupied P D v X := by
  refine ⟨hj,hi,fun i he => ?_⟩
  have hm := (measurable_pi_apply i).comp hj
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,(hu i he).congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hi s ⟨hs.1.le,hs.2⟩ i he
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact integral_congr_ae ((h.positive s ⟨hs.1.le,hs.2⟩).mono fun ω hw =>
      (Real.norm_of_nonneg (hw i he)).symm)

theorem occupied_of_mass (hl : 0 < l) (h : Law P D v X) (hj : Measurable (Function.uncurry X))
    {B : ℝ} (hb : ∀ s ∈ Icc 0 v, Integrable (fun ω => mass D l (X s ω)) P ∧
      (∫ ω, mass D l (X s ω) ∂P) ≤ B) :
    Occupied P D v X := by
  have hi (s) (hs : s ∈ Icc 0 v) (i) (he : i ∈ D) : Integrable (fun ω => X s ω i) P := by
    refine ((hb s hs).1.div_const l).mono'
      ((measurable_pi_apply i).comp (h.obs s hs)).aestronglyMeasurable ?_
    filter_upwards [h.positive s hs] with ω hw
    rw [Real.norm_of_nonneg (hw i he)]
    exact coordinate hl hw le_rfl he
  refine occupied_of_mean h hj hi ?_
  intro i he
  have hm := ((measurable_pi_apply i).comp hj).stronglyMeasurable.integral_prod_right' (ν := P)
  refine (integrable_const (B/l)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have ht : s ∈ Icc 0 v := ⟨hs.1.le,hs.2⟩
  change ‖∫ ω, X s ω i ∂P‖ ≤ B/l
  rw [Real.norm_of_nonneg (integral_nonneg_of_ae ((h.positive s ht).mono fun _ hw => hw i he))]
  refine le_trans (integral_mono_ae (hi s ht i he) ((hb s ht).1.div_const l)
    ((h.positive s ht).mono fun _ hw => coordinate hl hw le_rfl he)) ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right (hb s ht).2 hl.le

theorem finite_forward {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsFiniteMeasure Q]
    (l ξ γ α : ℝ) {x : Θ → State} (hi : ∀ i ∈ D, Integrable (fun ω => x ω i) Q) :
    Integrable (fun ω => forwardSize D l ξ γ α (x ω)) Q := by
  have h (i) : Integrable (fun ω => ext0 D (x ω) i) Q := by
    by_cases he : i ∈ D
    · simpa only [ext0,ite_eq_left he] using hi i he
    · simp [ext0,he]
  have hh (i) (he : i ∈ D) : Integrable (fun ω => ‖heat D l (x ω) i‖) Q :=
    ((((h (i-1)).add (h (i+1))).sub ((hi i he).const_mul 2)).div_const _).norm
  exact ((integrable_finsetSum D hh).const_mul l).add (integrable_const _)

theorem finite_dual {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsFiniteMeasure Q]
    {x : Θ → State} (hi : ∀ i ∈ D, Integrable (fun ω => x ω i) Q) :
    Integrable (fun ω => dualSize D (x ω)) Q :=
  (integrable_const 1).add (integrable_finsetSum D fun i he => (hi i he).norm)

theorem Occupied.forward (h : Occupied P D v X) (l ξ γ α : ℝ) :
    Moment P v X (forwardSize D l ξ γ α) :=
  ⟨h.joint,fun s hs => finite_forward l ξ γ α (x := X s) (h.fixed s hs),
    (finite_forward l ξ γ α (x := Function.uncurry X) h.total).integral_prod_left⟩

theorem Occupied.dual (h : Occupied P D v X) : Moment P v X (dualSize D) :=
  ⟨h.joint,fun s hs => finite_dual (x := X s) (h.fixed s hs),
    (finite_dual (x := Function.uncurry X) h.total).integral_prod_left⟩

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.occupied_of_mass
#print axioms Unified.Theory13.DC30.occupied_of_mass
#check Unified.Theory13.DC30.Occupied.forward
#print axioms Unified.Theory13.DC30.Occupied.forward
#check Unified.Theory13.DC30.Occupied.dual
#print axioms Unified.Theory13.DC30.Occupied.dual
