import Unified.Theory01.WhiteSuccessEvent

open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Gaussian
open Unified.Local16.Control Theory05.Walsh
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.WhiteSuccess

variable {D γ K C M q η δ N : ℝ} {n : ℕ} {S : Set ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {T : ℝ≥0}

theorem compact {A : ℝ →ᵇ ℝ} (hS : IsCompact S) (hs : Function.support A ⊆ S) :
    HasCompactSupport A :=
  hS.of_isClosed_subset isClosed_closure (closure_minimal hs hS.isClosed)

def floorProb (S : Set ℝ) (γ K N : ℝ) (T : ℝ≥0) :=
  (1/4) / Real.exp (capCost S γ K N T)

theorem floor_bounds (S : Set ℝ) (γ K N : ℝ) (T : ℝ≥0) :
    0 < floorProb S γ K N T ∧ floorProb S γ K N T ≤ 1 := by
  have h : 0 ≤ capCost S γ K N T :=
    mul_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) measureReal_nonneg
  unfold floorProb
  refine ⟨by positivity,(div_le_iff₀ (Real.exp_pos _)).mpr ?_⟩
  rw [one_mul]
  exact le_trans (by norm_num) (Real.one_le_exp_iff.mpr h)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F}

theorem transfer (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (A : ℝ →ᵇ ℝ)
    (hS : IsCompact S) (hs : Function.support A ⊆ S) (hk : ‖A‖ ≤ K)
    (hd : 16 ≤ D) (hm : 0 ≤ M) (hm' : pair μ (heatKernel D) ≤ M)
    (ht : 0 < (T:ℝ)) (hu : (T:ℝ) < 1) (hη : 0 < η)
    (hb : testBudget n C ((1-γ)/2) q δ N ≤ η/4)
    (f : Fin n → ℝ → ℝ)
    (hi : let Q := tilted W sol A (compact hS hs) N T
          ∀ i, Integrable (err A μ X T (f i)) Q ∧
            (∫ ω, err A μ X T (f i) ω ∂Q) ≤
              C * (δ + δ^((1-γ)/2) + N^(1-q) * δ^(-q/2))) :
    floorProb S γ K N T ≤ P.real (success A μ X f D M η T) := by
  let Q := tilted W sol A (compact hS hs) N T
  obtain ⟨hq,hiY,heY⟩ := half_mean sc reg sol A (compact hS hs) N hd ht hu hm'
  let : IsProbabilityMeasure Q := hq
  have hmQ := mass_quarter (Q:=Q) A hm hiY heY
  have htQ := tests_quarter (Q:=Q) A f hη hi hb
  have half := joint_half (Q:=Q) A f htQ hmQ
  let E := success A μ X f D M η T
  have like : Q.real E ^ 2 ≤ Real.exp (budget A γ N T) * P.real E :=
    (short_weak W sc reg sol A.continuous (compact hS hs) N T).2.1 E
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm (P.real _)]
  calc
    (1:ℝ)/4 = (1/2 : ℝ)^2 := by norm_num
    _ ≤ Q.real E ^ 2 := pow_le_pow_left₀ (by norm_num) half 2
    _ ≤ _ := like.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (cost_bound hS A hs hk γ N T)) measureReal_nonneg)

end Unified.Theory01.WhiteSuccess

namespace Unified.Theory01
open WhiteSuccess
universe v

/-- The time range, the height cutoff and the original-law lower bound
precede all sample spaces, starts, potentials and tests. Only the tilted
first absolute moments are inputs from the analytic test estimate. -/
theorem white_success_transfer {D M K C γ q η : ℝ} {S : Set ℝ}
    (hD : D = 32 ∨ D = 128) (hm : 0 ≤ M) (_hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hS : IsCompact S) (hg : 1/2 ≤ γ ∧ γ < 1) (hq : q ∈ Ioo (1:ℝ) 2)
    (n : ℕ) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
      ∃ N p : ℝ, 0 < N ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
        {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
        {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
        (W : WhiteNoise P F), Scalar W → ContinuousEnergy F P →
      ∀ (sol : Gaussian.Solution W γ μ X u), pair μ (heatKernel D) ≤ M →
      ∀ (A : ℝ →ᵇ ℝ) (hs : Function.support A ⊆ S), ‖A‖ ≤ K →
      ∀ f : Fin n → ℝ →ᵇ ℝ,
      let T := δ.toNNReal
      let Q := tilted W sol A (compact hS hs) N T
      (∀ i, Integrable (err A μ X T (f i)) Q ∧
        (∫ ω, err A μ X T (f i) ω ∂Q) ≤ C * (δ + δ^((1-γ)/2) + N^(1-q) * δ^(-q/2))) →
      p ≤ P.real (success A μ X (fun i => ⇑(f i)) D M η T) := by
  obtain ⟨δ₀,h₀,H⟩ := choose_cut hg.2 hq.1 hη C n
  refine ⟨δ₀,h₀,fun δ hd => ?_⟩
  obtain ⟨hu,N,hN,hb⟩ := H δ hd
  obtain ⟨hp,hp'⟩ := floor_bounds S γ K N δ.toNNReal
  refine ⟨hu,N,floorProb S γ K N δ.toNNReal,hN,hp,hp',?_⟩
  intro Ω m F P hP hc hf μ X u W sc reg sol hμ A hs hk f T Q hi
  have ht : (T:ℝ) = δ := Real.coe_toNNReal _ hd.1.le
  exact transfer (T:=T) (D:=D) sc reg sol A hS hs hk (by rcases hD with rfl|rfl <;> norm_num) hm hμ
    (by rw [ht]; exact hd.1) (by rw [ht]; exact hu) hη hb (fun i => ⇑(f i)) hi

/-- Absorption supplies the same lower bound without changing law or
constructing a positive-start solution. -/
theorem white_success_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Paths.Process Ω} {T : ℝ≥0} {n : ℕ}
    (A : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (D : ℝ) {η M : ℝ}
    (hη : 0 < η) (hm : 0 ≤ M) (hz : ∀ᵐ ω ∂P, X T ω = 0) :
    P.real (success A 0 X f D M η T) = 1 :=
  zero_success P A f hη hm hz

end Unified.Theory01
