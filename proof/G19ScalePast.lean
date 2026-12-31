import G19ScaleCounts
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

variable [F.IsComplete P]
theorem finite_section_past (D : MarkedPRM a P F) (h : predSet F E)
    (A : Window a) (hs : E ⊆ univ ×ˢ A.carrier) (t : ℝ≥0) (ht : ∀ z ∈ E, z.2.1 ≤ t) :
    Measurable[F t] (fun w => D.N w (Prod.mk w ⁻¹' E)) := by
  let g := E.indicator (fun _ => (1:ℝ))
  have sw : SimpleWindow a F g :=
    ⟨h.ind,⟨1,by intro z; by_cases hz : z ∈ E <;> simp [g,hz]⟩,
     A,fun z hz => indicator_of_notMem (fun he => hz (hs he).2) _⟩
  have mval := D.value_adapted sw t
  have mclock := clockMass_adapted h.ind a t
  have mx := (mval.add mclock.ennreal_toReal).ennreal_ofReal
  intro U hU
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (mx hU)
  filter_upwards [D.version A] with w hw
  have hf : D.N w A.carrier ≠ ∞ := by rw [hw]; exact ENNReal.natCast_ne_top _
  let C := Prod.mk w ⁻¹' E
  let J := {q : Point | q.1 ≤ t}
  have hC : MeasurableSet C := measurable_prodMk_left h.meas
  have hu : C ⊆ J := fun q hq => ht (w,q) hq
  have hc : D.N w C ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono fun q hq => (hs (show (w,q) ∈ E from hq)).2)
  have integ (M : Measure Point) : (∫ q in J, g (w,q) ∂M) = (M C).toReal := by
    change (∫ q in J, C.indicator (fun _ => (1:ℝ)) q ∂M) = _
    rw [integral_indicator_const _ hC,smul_eq_mul,mul_one,measureReal_def,
      Measure.restrict_apply hC,inter_eq_self_of_subset_left hu]
  change D.N w C ∈ U ↔ ENNReal.ofReal (D.value g t w + (intensity a (J ∩ C)).toReal) ∈ U
  rw [MarkedPRM.value,Stable.raw,integ,integ,inter_eq_self_of_subset_right hu,
    sub_add_cancel,ENNReal.ofReal_toReal hc]

theorem section_past (D : MarkedPRM a P F) (h : predSet F E)
    (t : ℝ≥0) (ht : ∀ z ∈ E, z.2.1 ≤ t) :
    Measurable[F t] (fun w => D.N w (Prod.mk w ⁻¹' E)) := by
  let U n := E ∩ (univ ×ˢ (exhaustion a n).carrier)
  have hu : Monotone U := fun _ _ hnm => inter_subset_inter_right _
    (prod_mono Subset.rfl (monotone_spanningSets _ hnm))
  have he : ⋃ n, U n = E := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets (intensity a) n by simp)
    exact mem_iUnion.mpr ⟨n,hp,trivial,hn⟩
  have eq (w : Ω) : D.N w (Prod.mk w ⁻¹' E) = ⨆ n, D.N w (Prod.mk w ⁻¹' U n) := by
    rw [← he,preimage_iUnion]
    exact Monotone.measure_iUnion (fun _ _ hnm => preimage_mono (hu hnm))
  simp_rw [eq]
  apply Measurable.iSup
  intro n
  have he' : predSet F (U n) := MeasurableSet.inter h (window_pred (F:=F) (exhaustion a n).measurable)
  exact finite_section_past D he' (exhaustion a n) inter_subset_right t (fun z hz => ht z hz.1)

theorem scaled_past (D B : MarkedPRM a P F) (un : UnitWeights F a.val r s)
    {C : Set Point} (hC : MeasurableSet C) (t : ℝ≥0) (hT : ∀ q ∈ C, q.1 ≤ t) :
    Measurable[F t] (fun w => scaledSum D B r s w C) := by
  have h := window_pred (F:=F) hC
  have he (w : Ω) : C = Prod.mk w ⁻¹' (univ ×ˢ C) := by ext; simp
  have h' (w) : scaledSum D B r s w C = D.N w (Prod.mk w ⁻¹' inverseLive r (univ ×ˢ C)) +
      B.N w (Prod.mk w ⁻¹' inverseLive s (univ ×ˢ C)) :=
    (congrArg (fun X => scaledSum D B r s w X) (he w)).trans
      (section_scaled un.1 un.2.1 w _ _ h)
  simp_rw [h']
  exact (section_past D (inverse_predictable un.1 h) t (fun z hz => hT (scaleMark r z.1 z.2) hz.1.2)).add
    (section_past B (inverse_predictable un.2.1 h) t (fun z hz => hT (scaleMark s z.1 z.2) hz.1.2))

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.finite_section_past
#print axioms SHEUnified.Group19.Triangle.finite_section_past
#check @SHEUnified.Group19.Triangle.section_past
#print axioms SHEUnified.Group19.Triangle.section_past
#check @SHEUnified.Group19.Triangle.scaled_past
#print axioms SHEUnified.Group19.Triangle.scaled_past

