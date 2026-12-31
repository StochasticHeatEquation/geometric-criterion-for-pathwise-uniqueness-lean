import Unified.Theory09.Actual

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a h : ℝ} {n : ℕ}
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

def noiseWeight (u : Paths.Field Ω) (w : ℝ → ℝ) (α : ℝ) (p : (Ω × ℝ) × ℝ) : ℝ :=
  weightedMass u w p.1 * fraction u w p ^ α

/-- The common coefficient z q^α is integrable against u^j on the actual
stopped product. The proof uses the upper mass cutoff as well as the floor. -/
theorem noise_weight_integrable (H : Paths.PathData P F α μ X u)
    (hα : 0 ≤ α) (ha : 0 < a) (hh : a ≤ h) (γ k x : ℝ) (hn : 0 < n) (T t : ℝ≥0) :
    Integrable (fun p => rate u (α*γ) p * noiseWeight u (weight h k x) α p)
      ((stopped P (shapeStop X u a (α*γ) n T t)).prod volume) := by
  obtain ⟨d,B,hd,hB,hw⟩ := stopped_window H ha hh (α*γ) |x| k hn T t
  have hm := weight_measurable (ha.trans_le hh) k x
  refine (shape_clock H ha (α*γ) n T t).mul_bdd (c := B*n * (B/d)^α)
    ((((weightedMass_measurable H.predictable hm).comp measurable_fst).mul
      ((fraction_measurable H.predictable hm).pow_const α)).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw] with p hp
  obtain ⟨hz,hq⟩ := hp h ⟨hh,le_rfl⟩ x le_rfl
  have hq₀ := Real.rpow_nonneg (hq p.2).1 α
  rw [noiseWeight,Real.norm_of_nonneg (mul_nonneg (hd.le.trans hz.1) hq₀)]
  exact mul_le_mul hz.2 (Real.rpow_le_rpow (hq p.2).1 (hq p.2).2 hα) hq₀ (by positivity)

/-- Transfer a statewise insertion formula to the stopped expectation.
R is the relative noise operator, J the physical one. -/
theorem insert_integral (H : Paths.PathData P F α μ X u)
    (hα : 0 ≤ α) (ha : 0 < a) (hh : a ≤ h) (γ k x : ℝ) (hn : 0 < n) (T t : ℝ≥0)
    (R J : Measure ℝ → ℝ → ℝ) {M : ℝ}
    (hpoint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], 0 < ∫ y, weight h k x y ∂ρ →
      ∀ y, let z := ∫ v, weight h k x v ∂ρ
           J ρ y = z * (weight h k x y / z)^α * R ρ y ∧ |R ρ y| ≤ M) :
    let ν := (stopped P (shapeStop X u a (α*γ) n T t)).prod volume
    let V := fun p : (Ω × ℝ) × ℝ => R (preState X p.1 : Measure ℝ) p.2
    let U := fun p : (Ω × ℝ) × ℝ => J (preState X p.1 : Measure ℝ) p.2
    AEStronglyMeasurable V ν →
    Integrable (fun p => rate u (α*γ) p * U p) ν ∧
    (∫ p, rate u (α*γ) p * U p ∂ν) =
      ∫ p, rate u (α*γ) p * noiseWeight u (weight h k x) α p * V p ∂ν := by
  intro ν V U hV
  have hz := (shape_coefficients H ha hh (α*γ) k x hn T t).1
  have he : ∀ᵐ p ∂ν, U p = noiseWeight u (weight h k x) α p * V p ∧ |V p| ≤ M := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz,
      Measure.quasiMeasurePreserving_fst.ae (stopped_left H _)] with p hp he'
    rw [noiseWeight,fraction,he']
    rw [he'] at hp
    exact hpoint (preState X p.1 : Measure ℝ) hp p.2
  have hi := (noise_weight_integrable H hα ha hh γ k x hn T t).mul_bdd (c := M) hV
    (he.mono fun _ hp => (Real.norm_eq_abs _).le.trans hp.2)
  have eq : (fun p => rate u (α*γ) p * U p) =ᵐ[ν]
      fun p => rate u (α*γ) p * noiseWeight u (weight h k x) α p * V p := by
    filter_upwards [he] with p hp
    rw [hp.1,mul_assoc]
  exact ⟨hi.congr eq.symm,integral_congr_ae eq⟩

end Unified.Theory09
