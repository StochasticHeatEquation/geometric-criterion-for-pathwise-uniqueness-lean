import SHEUnified.R2.InsertionAtoms
import SHEUnified.R2.CoefficientVersion

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- The same pointwise nonnegative representative is used in both domains.
It agrees even at the atoms of the driver, simultaneously on the horizon. -/
theorem nonnegative_driver_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) {c : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F c) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ B ∧ (p.2 ∉ U → c p.1 ω p.2 = 0)) :
    ∃ d, Multiplier F U d B ∧ (∀ s ω y, 0 ≤ d s ω y) ∧
      SameCoefficient P T U c U d ∧ SameCoefficient P T univ c U d ∧
      (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, c p.1 ω p.2 = d p.1 ω p.2) ∧
      ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
        c p.1 ω p.2.1 = d p.1 ω p.2.1 := by
  obtain ⟨b,hb,_,he⟩ := bounded_coefficient_version hu hp hB h
  let d := fun s ω y => |b s ω y|
  have hd : Multiplier F U d B := by
    refine ⟨?_,hB,?_,?_⟩
    · letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      have hpred : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => b z.1.1 z.1.2 z.2) := hb.pred
      change Measurable (fun z : (ℝ≥0 × Ω) × ℝ => |b z.1.1 z.1.2 z.2|)
      simpa only [Real.norm_eq_abs] using hpred.norm
    · intro s ω y
      simpa only [d,Real.norm_eq_abs,abs_abs] using hb.bound s ω y
    intro s ω y hy
    simp only [d,hb.supp s ω y hy,abs_zero]
  have eq : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, c p.1 ω p.2 = d p.1 ω p.2 := by
    filter_upwards [he,h] with ω h1 h2
    filter_upwards [h1,h2] with p h3 h4
    have e : c p.1 ω p.2 = b p.1 ω p.2 := by
      by_cases hy : p.2 ∈ U
      · simpa [spatial_value,hy] using h3
      exact (h4.2.2 hy).trans (hb.supp _ _ _ hy).symm
    exact (abs_of_nonneg h4.1).symm.trans (congrArg abs e)
  refine ⟨d,hd,fun _ _ _ => abs_nonneg _,?_,?_,eq,predictable_equal_at_atoms D hp hd.pred eq⟩
  · exact eq.mono fun _ hw => hw.mono fun p e => congrArg (spatial_value U p.2) e
  filter_upwards [eq] with ω hw
  filter_upwards [hw] with p e
  rw [e]
  by_cases hy : p.2 ∈ U
  · simp [spatial_value,hy]
  simp [spatial_value,hy,hd.supp _ _ _ hy]

/-- The pointwise fixed points involve the regularized coefficient. Return
both the equation and all deterministic-time readings to the original
predictable coefficient before patching. -/
theorem caps_original_input
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U)
    (A : Heat) {c d : ℝ≥0 → Ω → ℝ → ℝ}
    (pc : PredictableField F c) (pd : PredictableField F d)
    (he : SameCoefficient P T U d U c)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {G : Ω → ℝ × ℝ → ℝ} {K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {Z : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (hk : ∀ s φ, Measurable φ → Measurable (K s φ))
    (h : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) d (H i) G)
    (hx : ∀ s ≤ T, CapFormulas D s U d H (X s) (K s) (Z s)) :
    (∀ i : ℕ, HorizonCap D A T U (i+1 : ℝ) c (H i) G) ∧
      ∀ s ≤ T, CapFormulas D s U c H (X s) (K s) (Z s) := by
  constructor
  · intro i
    obtain ⟨hp,hf,hh⟩ := h i
    obtain ⟨J,hj,ej⟩ := hh T le_rfl
    refine ⟨hp,hf,J,same_jump_version D hu hu measurableSet_Ioc
      (fun _ e => e.1) pd pc hp he hj,?_⟩
    filter_upwards [ej,same_drift_version a hu hu A he (H i) (i+1 : ℝ)] with ω hw eq
    rw [← eq]
    exact hw
  intro s hs φ hm B hb i
  obtain ⟨J,hj⟩ := hx s hs φ hm B hb i
  exact ⟨J,cap_pair_version D hu hu pd pc (h i).1
    (same_coefficient_prefix he hs) (hk s φ hm) hj⟩

end SHEUnified.R2
