import Unified.Theory05.LevyVector

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]


variable {V : NoiseSet → Ω → ℝ}

def After (s : ℝ≥0) (A : NoiseSet) := ∀ p ∈ A.carrier, (s:ℝ) < p.1

/-- Joint characteristic function on every past event. -/
def EventLaw (V : NoiseSet → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω) :=
  ∀ (s : ℝ≥0) (d : ℕ) (B : Fin d → NoiseSet) (c : Fin d → ℝ),
    (∀ i, After s (B i)) → ∀ A, MeasurableSet[F s] A →
    (∫ ω in A, phase (∑ i, c i * V (B i) ω) ∂P) =
      (P.real A : ℂ) * normal (gram B c)

theorem finite_indep (hv : ∀ A, Measurable (V A)) (he : EventLaw V F P)
    (s : ℝ≥0) (B : Fin d → NoiseSet) (hb : ∀ i, After s (B i)) :
    Indep (F s) (MeasurableSpace.comap (fun ω i => V (B i) ω) inferInstance) P := by
  let Y := fun ω i => V (B i) ω
  have hy : Measurable Y := measurable_pi_iff.mpr fun i => hv _
  rw [Indep_iff]
  intro A U hA hU
  obtain ⟨S,hs,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  have hh : (P.restrict A).map Y = P A • P.map Y := by
    apply vector_factor hy
    intro c
    have hu := he s d B c hb univ MeasurableSet.univ
    simp only [setIntegral_univ,probReal_univ,Complex.ofReal_one,one_mul] at hu
    exact (he s d B c hb A hA).trans (congrArg ((P.real A : ℂ) * ·) hu.symm)
  have eq := congrArg (fun μ : Measure (Fin d → ℝ) => μ S) hh
  simpa only [Measure.map_apply hy hs,Measure.restrict_apply (hy hs),smul_apply,
    smul_eq_mul,inter_comm,Y] using eq

/-- Use the directed family of all finite reads as in Geometry BlockIndep.
No countability assumption on the noise indices is imposed. -/
theorem future (hv : ∀ A, Measurable (V A)) (he : EventLaw V F P) (s : ℝ≥0) :
    Indep (F s) (futureNoise V s) P := by
  classical
  let I := {A : NoiseSet // ∀ p ∈ A.carrier, (s:ℝ) < p.1}
  let G (S : Finset I) : MeasurableSpace Ω :=
    ⨆ i : S, MeasurableSpace.comap (V i.val.val) inferInstance
  have hg (S) : G S ≤ m := iSup_le fun i => (hv _).comap_le
  have hmono : Monotone G := by
    intro S T hST
    exact iSup_le fun i => le_iSup
      (fun j : T => MeasurableSpace.comap (V j.val.val) inferInstance) ⟨i.val,hST i.property⟩
  have hi (S : Finset I) : Indep (G S) (F s) P := by
    let e := Fintype.equivFin (↥S)
    let B := fun i => (e.symm i).val.val
    have h := finite_indep hv he s B (fun i => (e.symm i).val.property)
    refine indep_of_indep_of_le h.symm (iSup_le fun i => ?_) le_rfl
    let u := MeasurableSpace.comap (fun ω j => V (B j) ω) inferInstance
    have hm : Measurable[u] (fun ω j => V (B j) ω) := Measurable.of_comap_le le_rfl
    simpa only [Function.comp_def,B,Equiv.symm_apply_apply] using
      ((measurable_pi_apply (e i)).comp hm).comap_le
  have h := indep_iSup_of_monotone hi hg (F.le s) hmono
  refine indep_of_indep_of_le h.symm le_rfl (iSup_le fun i => ?_)
  exact le_trans (le_iSup
    (fun j : (↥({i} : Finset I)) => MeasurableSpace.comap (V j.val.val) inferInstance)
    ⟨i,Finset.mem_singleton_self _⟩) (le_iSup G {i})

#print axioms future
end Noise
end Theory05.Walsh
