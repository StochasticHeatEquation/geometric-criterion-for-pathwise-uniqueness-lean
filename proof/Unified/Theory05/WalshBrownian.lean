import Unified.Theory05.WalshPair

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} (p : PredictableField F K) (l : LocallySquareIntegrable P K)


def doubled (t : ℝ≥0) (ω : Ω) :=
  Real.exp (2 * localIntegral W p l t ω - 2 * energy K t ω)

theorem square_identity (t : ℝ≥0) (ω : Ω) :
    likelihood W p l t ω ^ 2 = Real.exp (energy K t ω) * doubled W p l t ω := by
  unfold likelihood doubled
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem likelihood_adapted (T : ℝ≥0) : StronglyAdapted F (cap (likelihood W p l) T) := by
  intro t
  have hm := ((localIntegral_spec W p l).2.2.1 (min t T)).measurable
  exact ((hm.sub ((p.measurable_pathEnergy (min t T)).ennreal_toReal.div_const 2)).exp).stronglyMeasurable.mono (F.mono (min_le_left _ _))

theorem true_density (T : ℝ≥0) {R : ℝ} (hb : ∀ t ≤ T, ∀ ω, energy K t ω ≤ R)
    (hl : PairLocal (cap (likelihood W p l) T) (cap (doubled W p l) T) F P) :
    Martingale (cap (likelihood W p l) T) F P ∧
    ∀ t, Integrable (fun ω => cap (likelihood W p l) T t ω ^ 2) P ∧
      (∫ ω, cap (likelihood W p l) T t ω ^ 2 ∂P) ≤ Real.exp R := by
  apply hl.true_of_square (likelihood_adapted W p l T) _ _
    (fun t ω => (positive W p l _ ω).le) (fun _ _ => (Real.exp_pos _).le) (Real.exp_pos R)
  · intro t ω
    unfold cap
    rw [square_identity]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb _ (min_le_right ..) ω))
      (Real.exp_pos _).le
  · simp [cap,initial]
  · funext ω
    simp [cap,doubled,(localIntegral_spec W p l).2.1,energy,pathEnergy]

def budget (A : ℝ → ℝ) (γ N : ℝ) (δ : ℝ≥0) : ℝ :=
  (rate A γ N δ * volume (Ioc (0:ℝ) δ)).toReal

omit m in
theorem bound {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    (u : Paths.Field Ω) {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    ∀ t ≤ δ, ∀ ω, energy (kernel A u γ N δ) t ω ≤ budget A γ N δ := by
  intro t ht ω
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (finite_rate ha hs γ N δ)
    measure_Ioc_lt_top.ne) ?_
  refine ((pathEnergy_mono _ ω) ht).trans ?_
  refine le_trans (lintegral_mono (μ := volume.restrict (Ioc (0:ℝ) δ))
    (rate_bound A u hg N δ ω)) ?_
  rw [lintegral_const,Measure.restrict_apply_univ]

theorem short_local (reg : ContinuousEnergy F P) (B : Fin d → NoiseSet)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable hu γ N δ
    let lk := kernel_local P ha hs u hg N δ
    let Z := likelihood W pk lk
    PairLocal (cap Z δ) (cap (doubled W pk lk) δ) F P →
    ProductLaw (cap Z δ) (shifted W B K) B F P →
    ItoRule F (law P (Z δ)) →
    IsProbabilityMeasure (law P (Z δ)) ∧ WhiteTests (shifted W B K) B F (law P (Z δ)) := by
  intro K pk lk Z hl
  exact exp_tests W pk lk reg B δ
    (true_density W pk lk δ (bound ha hs u hg N δ) hl).1

#print axioms short_local
end Theory05.Walsh
