import Unified.PoissonAtoms

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.MarkedPRM

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} (D : MarkedPRM a P F)

/-- A null exceptional set cannot contain a point of positive singleton mass.
This lets a sample-wise statement cover all atoms simultaneously. -/
theorem forall_atoms_of_ae {μ : Measure Point} {Q : Point → Prop}
    (h : ∀ᵐ p ∂μ, Q p) : ∀ p, μ {p} ≠ 0 → Q p := by
  intro p hp
  by_contra hn
  exact hp (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp h))

theorem all_atoms_ge_one :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 1 ≤ D.N ω {p} :=
  D.unit_atoms.mono fun _ h => forall_atoms_of_ae h

theorem finite_on_exhaustion :
    ∀ᵐ ω ∂P, ∀ n, D.N ω (spanningSets (intensity a) n) < ∞ := by
  apply ae_all_iff.mpr
  intro n
  let W : Window a := ⟨spanningSets (intensity a) n, measurableSet_spanningSets _ _,
    (measure_spanningSets_lt_top _ _).ne⟩
  filter_upwards [D.version W] with ω h
  exact lt_of_eq_of_lt h (ENNReal.natCast_lt_top _)

theorem sigmaFinite_ae : ∀ᵐ ω ∂P, SigmaFinite (D.N ω) := by
  filter_upwards [D.finite_on_exhaustion] with ω h
  exact sigmaFinite_iff.mpr ⟨⟨spanningSets (intensity a),fun _ => mem_univ _, h,
    iUnion_spanningSets _⟩⟩

theorem all_atoms_finite : ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} < ∞ := by
  filter_upwards [D.finite_on_exhaustion] with ω h p
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact (measure_mono (singleton_subset_iff.mpr hn)).trans_lt (h n)

/-- A fixed null set of the intensity is almost surely missed by the PRM. -/
theorem N_null_of_intensity_null {A : Set Point} (hm : MeasurableSet A)
    (h0 : intensity a A = 0) : ∀ᵐ ω ∂P, D.N ω A = 0 := by
  let W : Window a := ⟨A,hm,h0 ▸ ENNReal.zero_ne_top⟩
  have hw : (intensity a).real W.carrier = 0 := by
    change (intensity a A).toReal = 0
    rw [h0, ENNReal.toReal_zero]
  have hc : ∀ᵐ ω ∂P, D.count W ω = 0 := by
    apply (mem_ae_iff_prob_eq_one ((D.measurable W) (measurableSet_singleton 0))).mpr
    change P {ω | D.count W ω = 0} = 1
    rw [D.void_probability W, hw]
    simp
  filter_upwards [hc,D.version W] with ω h he
  exact he.trans (by rw [h,Nat.cast_zero])

theorem positive_marks : ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, 0 < p.2.2 := by
  let A : Set Point := univ ×ˢ univ ×ˢ Iic 0
  have hm : MeasurableSet A :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Iic)
  have h0 : intensity a A = 0 := by
    rw [show A = univ ×ˢ univ ×ˢ Iic 0 from rfl, intensity_rectangle, marks_nonpositive,
      mul_zero, mul_zero]
  filter_upwards [D.N_null_of_intensity_null hm h0] with ω h
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with p hp
  exact lt_of_not_ge fun hn => hp ⟨mem_univ _, mem_univ _,hn⟩

theorem all_atoms_positive :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.2.2 :=
  D.positive_marks.mono fun _ h => forall_atoms_of_ae h

end Unified.Stable.MarkedPRM
