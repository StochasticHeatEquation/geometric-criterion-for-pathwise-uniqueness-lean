import Unified.Theory05.WalshConcrete
import Unified.Theory05.WalshShift

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {H : Fin d → Field Ω} (hp : ∀ i, PredictableField F (H i)) (hl : ∀ i, LocallySquareIntegrable P (H i))

theorem simultaneous : CommonLaw (sample W hp hl) H F P :=
  all_stopped (scalar W) hp hl

theorem cross (c b : Fin d → ℝ) :
    Locally (fun Y => Martingale Y F P) F
      (fun t ω => (∑ i, c i * localIntegral W (hp i) (hl i) t ω) *
        (∑ j, b j * localIntegral W (hp j) (hl j) t ω) -
        ∑ i, ∑ j, c i * b j * cov (H i) (H j) t ω) P :=
  cross_local (scalar W) hp hl c b

theorem square (c : Fin d → ℝ) :
    Locally (fun Y => Martingale Y F P) F
      (fun t ω => (∑ i, c i * localIntegral W (hp i) (hl i) t ω)^2 -
        ∑ i, ∑ j, c i * c j * cov (H i) (H j) t ω) P :=
  square_local (scalar W) hp hl c

theorem original (B : Fin d → NoiseSet) : Coordinates (observations W B) B F P :=
  mask_coordinates W (scalar W) B

include W in
theorem clock_continuous (B : Fin d → NoiseSet) (c : Fin d → ℝ) :
    Continuous (quad (clock B) c) := by
  obtain ⟨ω,_,_,hc⟩ := (projected_energy W (fun i => mask_pred F (B i))
    (fun i => mask_local F P (B i)) c).2.exists
  simpa only [gram_mask] using hc

theorem original_tests (hi : ItoRule F P) (B : Fin d → NoiseSet) :
    WhiteTests (observations W B) B F P := by
  apply from_coordinates hi (original W B) _ (observations_adapted W B) _ (clock_continuous W B)
  · exact fun i => (localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).2.1
  · exact fun i => ae_of_all _ (localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).1.1



omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem regular : ContinuousEnergy F P := by
  intro K p l
  filter_upwards [realEnergy_regular p l] with ω h using h.2.2

variable {K : Field Ω} {D : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}

/-- Applying the scalar continuous Itô rule still requires proving the density and
stopped product identities for the actual shift under the original law. -/
theorem tilted (B : Fin d → NoiseSet) (pk : PredictableField F K)
    (lk : LocallySquareIntegrable P K) (hD : Density D Z F P)
    (hi : ItoRule F (law P D)) (hw : Products D Z (shifted W B K) B F P) :
    WhiteTests (shifted W B K) B F (law P D) :=
  product_tests regular W B pk lk hD hi hw

theorem tilted_gaussian (B : Fin d → NoiseSet) (pk : PredictableField F K)
    (lk : LocallySquareIntegrable P K) (hD : Density D Z F P)
    (hi : ItoRule F (law P D)) (hw : Products D Z (shifted W B K) B F P)
    (c : ℕ → Fin d → ℝ) {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[F (t 0)] A) :
    ∃ v : ℝ≥0, (v : ℝ) = windowSum B c t n ∧
      ((law P D).restrict A).map (pathSum (shifted W B K) c t n) =
        law P D A • gaussianReal 0 v := by
  have := hD.probability
  exact white_path_gaussian (tilted W B pk lk hD hi hw) c ht n hA

#print axioms simultaneous
#print axioms cross
#print axioms square
#print axioms original
#print axioms tilted_gaussian
end Theory05.Walsh
