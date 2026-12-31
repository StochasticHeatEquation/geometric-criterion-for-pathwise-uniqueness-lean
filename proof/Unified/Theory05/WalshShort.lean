import Unified.Theory05.WalshControl

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} (p : PredictableField F K) (l : LocallySquareIntegrable P K)

def likelihood (t : ℝ≥0) (ω : Ω) :=
  Real.exp (localIntegral W p l t ω - energy K t ω / 2)

theorem initial : likelihood W p l 0 = fun _ => 1 := by
  funext ω
  simp [likelihood,(localIntegral_spec W p l).2.1,energy,pathEnergy]

theorem positive (t : ℝ≥0) (ω : Ω) : 0 < likelihood W p l t ω := Real.exp_pos _

theorem exp_tests (reg : ContinuousEnergy F P) (B : Fin d → NoiseSet) (T : ℝ≥0)
    (hm : Martingale (cap (likelihood W p l) T) F P)
    (hw : ProductLaw (cap (likelihood W p l) T) (shifted W B K) B F P)
    (hi : ItoRule F (law P (likelihood W p l T))) :
    IsProbabilityMeasure (law P (likelihood W p l T)) ∧
      WhiteTests (shifted W B K) B F (law P (likelihood W p l T)) := by
  have hz : cap (likelihood W p l) T 0 =ᵐ[P] fun _ => 1 :=
    EventuallyEq.of_eq (by simp [cap,initial])
  have hp := ae_of_all P (positive W p l T)
  have hd : Density (likelihood W p l T) (cap (likelihood W p l) T) F P := by
    have ht : ∀ᵐ ω ∂P, 0 ≤ cap (likelihood W p l) T T ω := by
      simpa only [cap,min_self] using hp.mono (fun _ h => h.le)
    have hc : cap (cap (likelihood W p l) T) T = cap (likelihood W p l) T := by
      funext t
      simp [cap]
    have he : cap (likelihood W p l) T T = likelihood W p l T := by simp [cap]
    simpa only [hc,he] using terminal_density hm T hz ht
  exact ⟨hd.probability,product_tests reg W B p l hd hi (hd.products (hd.nonzero hp) hw)⟩

theorem short_tests (reg : ContinuousEnergy F P) (B : Fin d → NoiseSet)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let Z := likelihood W (kernel_pred ha.measurable hu γ N δ) (kernel_local P ha hs u hg N δ)
    Martingale (cap Z δ) F P → ProductLaw (cap Z δ) (shifted W B K) B F P →
    ItoRule F (law P (Z δ)) →
    IsProbabilityMeasure (law P (Z δ)) ∧ WhiteTests (shifted W B K) B F (law P (Z δ)) :=
  exp_tests W _ _ reg B δ

#print axioms short_tests
end Theory05.Walsh
