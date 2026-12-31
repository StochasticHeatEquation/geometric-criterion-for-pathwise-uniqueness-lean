import K3StableShift
import Mathlib.Probability.Process.Adapted

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory10 Group13.Band
namespace SHEUnified.K3.Cut
-- Adapted from 710c9d1 Unified/DotTakeover/Group06Retained.lean, lines 19-58.

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Same underlying points, completed ambient measurable space. -/
abbrev ambient (Q : Measure Ω) : MeasurableSpace Ω :=
  NullMeasurableSpace.instMeasurableSpace (μ := Q)

abbrev completedLaw (Q : Measure Ω) : Measure (NullMeasurableSpace Ω Q) := Q.completion

def augmentedFiltration (F : Filtration ℝ≥0 m) (Q : Measure Ω) :
    Filtration ℝ≥0 (ambient Q) where
  seq t := augmented Q (F t)
  mono' := by
    rintro r s hrs S ⟨V,hV,he⟩
    exact ⟨V,F.mono hrs _ hV,he⟩
  le' := by
    rintro t S ⟨V,hV,he⟩
    have h : MeasurableSet V := F.le t _ hV
    exact (show NullMeasurableSet V Q from h.nullMeasurableSet).congr he.symm

abbrev usual (F : Filtration ℝ≥0 m) (Q : Measure Ω) : Filtration ℝ≥0 (ambient Q) :=
  (augmentedFiltration F Q).rightCont

theorem usual_eq (F : Filtration ℝ≥0 m) (Q : Measure Ω) (r : ℝ≥0) :
    usual F Q r = usualPast F Q r :=
  Filtration.rightCont_eq (augmentedFiltration F Q) r

theorem original_le (F : Filtration ℝ≥0 m) (Q : Measure Ω) (r : ℝ≥0) :
    F r ≤ usual F Q r := by
  intro S hs
  apply (augmentedFiltration F Q).le_rightCont r
  exact ⟨S,hs,EventuallyEqSet.rfl⟩

theorem usual_complete (F : Filtration ℝ≥0 m) (Q : Measure Ω) :
    (usual F Q).IsComplete (completedLaw Q) := by
  constructor
  intro S hS r
  apply (augmentedFiltration F Q).le_rightCont r
  refine ⟨∅,@MeasurableSet.empty Ω (F r),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (show Q S = 0 from hS)] with ω hw
  exact iff_of_false hw (notMem_empty _)


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)

theorem lift_map {E : Type*} [MeasurableSpace E] {Q : Measure Ω}
    {X : Ω → E} (h : Measurable X) : @Measure.map Ω E (ambient Q) _ X (completedLaw Q) = Q.map X := by
  have l : m ≤ ambient Q := fun S hS => (show MeasurableSet S from hS).nullMeasurableSet
  ext S hs
  exact (Measure.map_apply (μ:=completedLaw Q) (h.mono l le_rfl) hs).trans (Measure.map_apply (μ:=Q) h hs).symm

def complete_driver [IsProbabilityMeasure (P[|absent D B])]
    [IsProbabilityMeasure (completedLaw (P[|absent D B]))] :
    @Restricted a B.carrierᶜ (NullMeasurableSpace Ω (P[|absent D B])) _ (completedLaw (P[|absent D B])) _ (usual F (P[|absent D B])) where
  band := B.measurable.compl
  N := D.N
  eval A h := (D.eval A h).mono (fun S hS => (show MeasurableSet S from hS).nullMeasurableSet) le_rfl
  count A := D.count (kept B A)
  measurable A := (D.measurable _).mono (fun S hS => (show MeasurableSet S from hS).nullMeasurableSet) le_rfl
  version A := (driver D B).version A
  poisson A := (lift_map (D.measurable (kept B A))).trans ((driver D B).poisson A)
  disjoint n A hd := by
    apply (iIndepFun_iff _ _ _).mpr
    intro s f hf
    exact (iIndepFun_iff _ _ _).mp ((driver D B).disjoint n A hd) s hf
  past t A ht := ((driver D B).past t A ht).mono (original_le F _ t) le_rfl
  future t := by
    rw [usual_eq]
    apply (Indep_iff _ _ _).mpr
    intro S E hs he
    exact (Indep_iff _ _ _).mp (usual_future D B t) S E hs he

theorem complete_exists :
    let Q := P[|absent D B]
    ∃ _p : IsProbabilityMeasure Q, ∃ _q : IsProbabilityMeasure (completedLaw Q),
      (usual F Q).IsComplete (completedLaw Q) ∧ (usual F Q).IsRightContinuous ∧
      ∃ R : @Restricted a B.carrierᶜ (NullMeasurableSpace Ω Q) _ (completedLaw Q) _ (usual F Q), R.N = D.N ∧
        ∀ k J, R.Integral k J ↔ (driver D B).Integral k J := by
  intro Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  exact ⟨inferInstance,inferInstance,usual_complete F Q,inferInstance,complete_driver D B,rfl,fun _ _ => Iff.rfl⟩
#print axioms complete_exists
end SHEUnified.K3.Cut