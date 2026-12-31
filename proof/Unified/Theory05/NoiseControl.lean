import Unified.Theory05.NoiseVersion
import Unified.Theory05.NoiseRectangle

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

open Unified

omit m in
/-- Pairing with the actual weak noise coefficient. This identifies the
integrands, independently of any stochastic integral approximation. -/
theorem drift_pair (A : ℝ → ℝ) (u : Paths.Field Ω) (γ N : ℝ) (δ : ℝ≥0)
    (φ : ℝ → ℝ) (ω : Ω) (z : ℝ × ℝ) :
    readAt (fun s w y => φ y * (Real.sqrt 2 * (u s w y : ℝ) ^ γ)) ω z *
      readAt (kernel A u γ N δ) ω z =
    if z.1 ∈ Ioc 0 (δ:ℝ) ∧ (u z.1.toNNReal ω z.2 : ℝ) ≤ N then
      φ z.2 * (A z.2 * (u z.1.toNNReal ω z.2 : ℝ) / (δ:ℝ)) else 0 := by
  unfold readAt
  rw [mul_assoc]
  have ht : z.1.toNNReal ∈ Ioc 0 δ ↔ z.1 ∈ Ioc 0 (δ:ℝ) := by
    simpa only [NNReal.coe_zero] using in_time (s := 0) (t := δ) z.1
  by_cases h : z.1 ∈ Ioc 0 (δ:ℝ)
  · rw [drift A u γ N δ _ (ht.mpr h)]
    by_cases hu : (u z.1.toNNReal ω z.2 : ℝ) ≤ N <;> simp [h,hu]
  simp only [kernel,timeWindow,ite_eq_right (mt ht.mp h),mul_zero]
  simp [h]

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

/-- One law and one noise, chosen before the finite family, time horizon,
spatial rectangle and predictable coefficient. The sign here is the one
used to rewrite the old stochastic integral in the tilted equation. -/
theorem short_white (sc : Scalar W) (reg : ContinuousEnergy F P)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable hu γ N δ
    let lk := kernel_local P ha hs u hg N δ
    let Z := likelihood W pk lk
    let Q := law P (Z δ)
    ∃ _hprob : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧ F.IsComplete Q ∧
      ∃ V : WhiteNoise Q F, V.value = value W K ∧
      (∀ d (B : Fin d → NoiseSet) i (t : ℝ≥0), (∀ z ∈ (B i).carrier, z.1 ≤ (t:ℝ)) →
        shifted W B K i t =ᵐ[Q] V.value (B i) ∧ shifted W B K i t =ᵐ[P] V.value (B i)) ∧
      ∀ (D : SpatialCell) (s t : ℝ≥0) (η : Ω → ℝ) (hst : s ≤ t)
        (hη : Measurable[F s] η) (hp : MemLp η 2 P) (hq : MemLp η 2 Q),
        ⇑(predictableIntegral W (D.predictable_field s t hη) (cell_mem D hst hη hp)) =ᵐ[Q]
          fun ω => predictableIntegral V (D.predictable_field s t hη) (cell_mem D hst hη hq) ω +
            ∫ z, readAt (D.field s t η) ω z * readAt K ω z := by
  intro K pk lk Z Q
  obtain ⟨hprob,hQ,hP,V,hv⟩ := short_noise W sc reg ha hs hu hg N δ
  have hc : F.IsComplete Q := ⟨fun _ h t =>
    Filtration.IsComplete.measurableSet_of_null (hP h) t⟩
  refine ⟨hprob,hQ,hP,hc,V,hv,fun _ => bounded_read W V sc hQ hP hv,?_⟩
  intro D s t η hst hη hp hq
  filter_upwards [predictable_shift W V D hQ hv hst hη hp hq] with ω h
  exact (eq_sub_iff_add_eq.mp h).symm

#print axioms short_white
end Noise
end Theory05.Walsh
