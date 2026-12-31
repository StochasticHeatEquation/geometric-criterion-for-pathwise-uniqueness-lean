import Unified.Theory05.ProbeShift

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

/-- The density, equivalent laws and all stopped tests refer to the same
control, chosen before the size and members of the family of noise sets.
The two pinned Walsh interfaces are explicit for Foundation-only builds. -/
theorem short_control_law (sc : Scalar W) (reg : ContinuousEnergy F P)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable hu γ N δ
    let lk := kernel_local P ha hs u hg N δ
    let Z := likelihood W pk lk
    let Q := law P (Z δ)
    Martingale (cap Z δ) F P ∧
    (∀ t, Integrable (fun ω => cap Z δ t ω ^ 2) P ∧
      (∫ ω, cap Z δ t ω ^ 2 ∂P) ≤ Real.exp (budget A γ N δ)) ∧
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ d : ℕ, ∀ B : Fin d → NoiseSet,
      let M := shifted W B K
      ProductLaw (cap Z δ) M B F P ∧ WhiteTests M B F Q ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime F τ →
        (∀ i, Martingale (fun t ω => cap Z δ t ω * stoppedProcess (M i) τ t ω) F P) ∧
        ∀ i j, Martingale (fun t ω => cap Z δ t ω * stoppedProcess
          (fun s x => M i s x * M j s x - clock B i j s) τ t ω) F P := by
  intro K pk lk Z Q
  have hj := joint_of_scalar W pk lk sc (d := 0) Fin.elim0
  have hl := Joint.exponentials W pk lk hj reg Grid.real_ito δ
  have hb := bound ha hs u hg N δ
  obtain ⟨hm,hb₂⟩ := true_density W pk lk δ hb hl
  have hQ : IsProbabilityMeasure Q :=
    (short_probes W (d := 0) Fin.elim0 sc reg ha hs hu hg N δ).1
  have hmz : Measurable (Z δ) := by
    simpa only [cap,min_self] using ((hm.1 δ).mono (F.le δ)).measurable
  have hpos : P ≪ Q := withDensity_absolutelyContinuous' hmz.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun ω => (ENNReal.ofReal_pos.mpr (positive W pk lk δ ω)).ne')
  refine ⟨hm,hb₂,hQ,withDensity_absolutelyContinuous _ _,hpos,?_⟩
  intro d B M
  have he := Tilt.ends A u γ N δ
  have hf := Tilt.kernel_finite ha hs u hg N δ
  exact ⟨Joint.products W pk lk B (joint_of_scalar W pk lk sc B) sc reg he hf hb,
    (short_probes W B sc reg ha hs hu hg N δ).2,
    fun _ hτ => products_at W pk lk B sc reg he hf hb hm hτ⟩

#check Theory05.Walsh.short_control_law
#print axioms Theory05.Walsh.short_control_law
end Theory05.Walsh
