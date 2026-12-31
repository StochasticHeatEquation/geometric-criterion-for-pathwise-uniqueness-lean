import Unified.Theory05.NoiseEvent

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} {δ : ℝ≥0} {Q : Measure Ω} [IsProbabilityMeasure Q]

theorem gaussian (sc : Scalar W) (reg : ContinuousEnergy F P)
    (p : PredictableField F K) (l : LocallySquareIntegrable P K)
    (he : Tilt.Ends K δ) (hQ : Q ≪ P) (B : Fin d → NoiseSet)
    (ht : WhiteTests (shifted W B K) B F Q) (c : Fin d → ℝ) :
    ∃ v : ℝ≥0, (v : ℝ) = gram B c ∧
      Q.map (fun ω => ∑ i, c i * value W K (B i) ω) = gaussianReal 0 v := by
  let v : ℝ≥0 := ⟨gram B c,gram_nonneg B c⟩
  let Y := fun ω => ∑ i, c i * value W K (B i) ω
  have hy : Measurable Y :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable W reg p l he _)
  refine ⟨v,rfl,?_⟩
  suffices h : (Q.restrict univ).map Y = Q univ • gaussianReal 0 v by simpa using h
  apply gaussian_map hy v
  intro u
  have hw := full_event W sc reg p l he hQ ht (s := 0) (fun _ => Or.inl rfl)
    (fun i => u * c i) (A := univ) MeasurableSet.univ
  have hs : gram B (fun i => u * c i) = u^2 * gram B c := by
    simp only [gram,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hs] at hw
  simpa only [Y,show (v:ℝ) = gram B c from rfl,Finset.mul_sum,mul_assoc] using hw

def build (sc : Scalar W) (reg : ContinuousEnergy F P)
    (p : PredictableField F K) (l : LocallySquareIntegrable P K)
    (he : Tilt.Ends K δ) (hQ : Q ≪ P)
    (ht : ∀ d (B : Fin d → NoiseSet), WhiteTests (shifted W B K) B F Q) :
    WhiteNoise Q F where
  value := value W K
  measurable := measurable W reg p l he
  past := past W reg p l
  gaussian d B := gaussian W sc reg p l he hQ B (ht d B)
  future := future (measurable W reg p l he) (fun _ d B c hb _ ha =>
    full_event W sc reg p l he hQ (ht d B) (fun i => Or.inr (hb i)) c ha)

open Unified
theorem short_noise (sc : Scalar W) (reg : ContinuousEnergy F P)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable hu γ N δ
    let lk := kernel_local P ha hs u hg N δ
    let Z := likelihood W pk lk
    let Q := law P (Z δ)
    ∃ _hprob : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧
      ∃ V : WhiteNoise Q F, V.value = value W K := by
  intro K pk lk Z Q
  obtain ⟨_,_,hprob,hQ,hP,ht⟩ := short_control_law W sc reg ha hs hu hg N δ
  exact ⟨hprob,hQ,hP,build W sc reg pk lk (Tilt.ends A u γ N δ) hQ
    (fun d B => (ht d B).2.1),rfl⟩

#print axioms short_noise
end Noise
end Theory05.Walsh
