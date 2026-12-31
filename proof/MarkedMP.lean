import GeneralMP
open MeasureTheory ProbabilityTheory Unified.Stable
open scoped ENNReal NNReal
noncomputable section
namespace TakeoverMP.General
variable {E Ω : Type} [MeasurableSpace E] [m : MeasurableSpace Ω]
  {a : Measure E} {P : Measure Ω} [IsProbabilityMeasure P]

theorem of_counts (N : Ω → Measure E) (mn : Measurable N)
    (C : Window a → Ω → ℕ)
    (ver : ∀ A, ∀ᵐ ω ∂P, N ω A.carrier = (C A ω : ℝ≥0∞))
    (law : ∀ A, P.map (C A) = poissonMeasure (a A.carrier).toNNReal)
    (ind : ∀ n (A : Fin n → Window a),
      Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier) →
      iIndepFun (fun i => C (A i)) P) :
    PRM a (P.map N) := by
  have eq (A : Window a) : C A =ᵐ[P] readNat A ∘ N := by
    filter_upwards [ver A] with ω h
    simp [readNat,h]
  constructor
  · intro A
    apply (ae_map_iff mn.aemeasurable
      (measurableSet_eq_fun (Measure.measurable_coe A.measurable)
        ((measurable_of_countable (fun j : ℕ => (j:ℝ≥0∞))).comp (read_meas A)))).mpr
    filter_upwards [ver A,eq A] with ω h e
    exact h.trans (congrArg Nat.cast e)
  · intro A
    rw [Measure.map_map (read_meas A) mn,← Measure.map_congr (eq A),law]
  · intro n A hd
    have hi : iIndepFun (fun i => readNat (A i) ∘ N) P :=
      (ind n A hd).congr (fun i => eq _)
    have : IsProbabilityMeasure (P.map N) :=
      (Measure.isProbabilityMeasure_map_iff mn.aemeasurable).mpr inferInstance
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (read_meas (A i)).aemeasurable),
      Measure.map_map (measurable_pi_iff.mpr fun i => read_meas (A i)) mn]
    simp_rw [Measure.map_map (read_meas _) mn]
    exact hi.map_fun_eq_pi_map (fun i => ((read_meas (A i)).comp mn).aemeasurable)

variable {δ : Index} {F : Filtration ℝ≥0 m}

def asWindow (A : Window (intensity δ)) : Unified.Stable.Window δ :=
  ⟨A.carrier,A.measurable,A.finite⟩

theorem of_marked (D : MarkedPRM δ P F) : PRM (intensity δ) (P.map D.N) :=
  of_counts D.N (Measure.measurable_of_measurable_coe _ D.eval)
    (fun A => D.count (asWindow A)) (fun A => D.version (asWindow A))
    (fun A => D.law (asWindow A)) (fun n A hd => D.disjoint n (asWindow ∘ A) hd)

#print axioms of_counts
#print axioms of_marked
#check poisson_count_means_proof
end TakeoverMP.General
