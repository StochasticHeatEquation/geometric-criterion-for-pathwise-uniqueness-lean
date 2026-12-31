import Unified.Theory13.Compensation

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Unified.Theory13

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {dt : Measure ℝ≥0} [IsFiniteMeasure dt]
  {κ : Measure ℝ} {ε : ℝ} {N : Ω → Measure Point}

theorem cutoff_finite (hε : 0 < ε)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε))) :
    IsFiniteMeasure (κ.restrict (Ici ε)) := by
  constructor
  have h := hk.measure_ge_lt_top hε
  change κ.restrict (Ici ε) (Ici ε) < ∞ at h
  simpa only [Measure.restrict_apply measurableSet_Ici, inter_self,
    Measure.restrict_apply_univ] using h

def box (B : ℝ) : Set Point := {p | 0 < p.2.2 ∧ p.2.2 ≤ B}

theorem box_finite {K : Measure ℝ} [IsFiniteMeasure K]
    (hN : HasCompensator P F dt K N) (B : ℝ) :
    ∀ᵐ ω ∂P, N ω (box B) < ∞ := by
  let g : Test Ω := fun p => (Ioc 0 B).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2
  have hg : Measurable[F.predictable.prod inferInstance] g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ha : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.2) := measurable_snd.snd
    have hind : Measurable ((Ioc 0 B).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator measurableSet_Ioc
    exact hind.comp ha
  obtain ⟨hm, h⟩ := hN g hg
  have hraw : raw N g = fun ω => N ω (box B) := by
    funext ω
    have hcoord : Measurable (fun p : Point => p.2.2) := measurable_snd.snd
    have hbox : MeasurableSet (box B) := hcoord (show MeasurableSet (Ioc 0 B) from measurableSet_Ioc)
    change (∫⁻ p, (box B).indicator (fun _ => (1 : ℝ≥0∞)) p ∂N ω) = _
    rw [lintegral_indicator hbox,
      setLIntegral_const, one_mul]
  rw [hraw] at hm h
  apply ae_lt_top' hm
  rw [h]
  simp only [g, lintegral_indicator measurableSet_Ioc, one_mul, lintegral_const]
  finiteness

/-- Distinct points in a counting measure carry at least unit mass.
No simplicity or deterministic bound on their number is required. -/
theorem finite_atoms (ν : Measure Point) {A : Set Point} (h : ν A < ∞) :
    {p ∈ A | 1 ≤ ν {p}}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
  obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf n
  apply hn.not_ge
  calc
    (n : ℝ≥0∞) = ∑ _p ∈ s, (1 : ℝ≥0∞) := by simp [hc]
    _ ≤ ∑ p ∈ s, ν {p} := Finset.sum_le_sum fun i hi => (hs hi).2
    _ = ν s := sum_measure_singleton
    _ ≤ ν A := measure_mono fun i hi => (hs hi).1

theorem finite_candidates (hε : 0 < ε)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hN : HasCompensator P F dt (κ.restrict (Ici ε)) N) (B : ℝ) :
    ∀ᵐ ω ∂P, {p ∈ box B | 1 ≤ N ω {p}}.Finite := by
  let := cutoff_finite hε hk
  exact (box_finite hN B).mono fun ω h => finite_atoms _ h

omit mΩ in
/-- An accepted atom contributes the entire mark, even at the stopping time. -/
theorem atom_lower {q : ℝ≥0 × Ω → ℝ} {ω : Ω} {p : Point}
    (ha : 0 < p.2.2) (hh : p.2.2 ≤ q (p.1,ω)) (hc : 1 ≤ N ω {p}) :
    ENNReal.ofReal p.2.1 ≤ raw N (accepted q) ω := by
  calc
    _ = ENNReal.ofReal p.2.1 * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal p.2.1 * N ω {p} := mul_le_mul_right hc _
    _ = ∫⁻ r, ({p} : Set Point).indicator (fun _ => ENNReal.ofReal p.2.1) r ∂N ω := by
      rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const]
    _ ≤ _ := by
      apply lintegral_mono
      intro r
      by_cases h : r = p
      · subst r
        simp [accepted, ha, hh]
      · simp [h]

#print axioms finite_candidates
#print axioms atom_lower
end Unified.Theory13
