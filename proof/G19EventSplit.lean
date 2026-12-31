import G19Restricted
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open TopologicalSpace
open scoped ProbabilityTheory
variable {Ω Λ E T : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Y : Ω → E} {V : ℕ → Ω → T} {Z : Λ → T} {p : Λ → Ω}

variable [TopologicalSpace T] [BorelSpace T] [MetrizableSpace T] [SecondCountableTopology T]
  {R S : MeasurableSpace Ω} {A B : Set Ω}

theorem past_cost (hr : R ≤ m) (hs : S ≤ m) (hi : Indep R S P)
    (ha : MeasurableSet[R] A) (hb : MeasurableSet[S] B)
    {X : Ω → T} (hx : Measurable[R] X) (g : T →ᵇ ℝ) :
    (∫ w in A ∩ B, g (X w) ∂P) = P.real B * ∫ w in A, g (X w) ∂P := by
  let x := A.indicator (fun w => g (X w))
  have h : Measurable[R] x := (g.continuous.measurable.comp hx).indicator ha
  have ind := indep_of_indep_of_le_right hi.symm h.comap_le
  have e := ind.setIntegral_eq_mul hs (f:=id)
    ((h.mono hr le_rfl).aemeasurable) hb measurable_id.aestronglyMeasurable
  change (∫ w in B, x w ∂P) = P.real B * ∫ w, x w ∂P at e
  unfold x at e
  rwa [integral_indicator (hr _ ha),integral_indicator (hr _ ha),Measure.restrict_restrict (hr _ ha)] at e

theorem event_factor (hr : R ≤ m) (hs : S ≤ m) (hi : Indep R S P)
    (ha : MeasurableSet[R] A) (hb : MeasurableSet[S] B)
    (hv : ∀ n, Measurable[R] (V n)) (hz : Measurable Z)
    (e : EventConvergence (m:=m) P V Q p Z) :
    (Q.restrict (p ⁻¹' (A ∩ B))).map Z = P B • ((Q.restrict (p ⁻¹' A)).map Z) := by
  letI : MeasurableSpace Ω := m
  haveI : IsFiniteMeasure (P B • ((Q.restrict (p ⁻¹' A)).map Z)) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top (measure_lt_top P _) (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_smul_measure,integral_map hz.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hz.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  exact tendsto_nhds_unique_of_eventuallyEq (e _ ((hr _ ha).inter (hs _ hb)) g)
    ((e _ (hr _ ha) g).const_mul (P.real B))
    (Eventually.of_forall fun n => past_cost hr hs hi ha hb (hv n) g)

def pastEvents (p : Λ → Ω) (Z : Λ → T) (R : MeasurableSpace Ω) : Set (Set Λ) :=
  {D | ∃ A C, MeasurableSet[R] A ∧ MeasurableSet C ∧ p ⁻¹' A ∩ Z ⁻¹' C = D}

theorem event_independence (hr : R ≤ m) (hs : S ≤ m) (hi : Indep R S P)
    (hp : @MeasurePreserving Λ Ω l m p Q P) (hv : ∀ n, Measurable[R] (V n)) (hz : Measurable Z)
    (e : EventConvergence (m:=m) P V Q p Z) :
    Indep (R.comap p ⊔ MeasurableSpace.comap Z inferInstance) (S.comap p) Q := by
  letI : MeasurableSpace Ω := m
  let L := pastEvents p Z R
  let M := {D | MeasurableSet[S.comap p] D}
  have ml : ∀ D ∈ L, MeasurableSet D := by
    rintro _ ⟨A,C,hA,hC,rfl⟩
    exact (hp.measurable (hr _ hA)).inter (hz hC)
  have mm : ∀ D ∈ M, MeasurableSet D :=
    fun D hD => (MeasurableSpace.comap_mono hs).trans hp.measurable.comap_le D hD
  have cl : IsPiSystem L := by
    rintro _ ⟨A,C,hA,hC,rfl⟩ _ ⟨A',C',hA',hC',rfl⟩ _
    refine ⟨A ∩ A',C ∩ C',hA.inter hA',hC.inter hC',?_⟩
    simp only [preimage_inter]
    exact inter_inter_inter_comm _ _ _ _
  have cm : IsPiSystem M := by
    intro D hD E hE _
    exact @MeasurableSet.inter Λ (S.comap p) D E hD hE
  have sl : R.comap p ⊔ MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.generateFrom L := by
    refine sup_le ?_ ?_
    · rintro _ ⟨A,hA,rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (show _ ∈ L from ⟨A,univ,hA,MeasurableSet.univ,by rw [preimage_univ,inter_univ]⟩)
    rintro _ ⟨C,hC,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (show _ ∈ L from ⟨univ,C,MeasurableSet.univ,hC,by rw [preimage_univ,univ_inter]⟩)
  have sm : S.comap p ≤ MeasurableSpace.generateFrom M := fun _ hD =>
    MeasurableSpace.measurableSet_generateFrom hD
  refine indep_of_indep_of_le (IndepSets.indep' ml mm cl cm ?_) sl sm
  rw [IndepSets_iff]
  rintro _ _ ⟨A,C,hA,hC,rfl⟩ ⟨B,hB,rfl⟩
  have w := congrArg (fun μ : Measure T => μ C) (event_factor hr hs hi hA hB hv hz e)
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply hz hC,Measure.restrict_apply (hz hC),
    preimage_inter] at w
  rw [hp.measure_preimage (hs _ hB).nullMeasurableSet,mul_comm]
  simpa only [inter_left_comm,inter_assoc,inter_comm] using w

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.past_cost
#print axioms SHEUnified.Group19.Triangle.past_cost
#check @SHEUnified.Group19.Triangle.event_factor
#print axioms SHEUnified.Group19.Triangle.event_factor
#check @SHEUnified.Group19.Triangle.pastEvents
#print axioms SHEUnified.Group19.Triangle.pastEvents
#check @SHEUnified.Group19.Triangle.event_independence
#print axioms SHEUnified.Group19.Triangle.event_independence

