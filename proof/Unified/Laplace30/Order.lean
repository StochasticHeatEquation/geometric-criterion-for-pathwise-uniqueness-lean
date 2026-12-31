import Unified.Laplace30.StateTight
import Unified.Laplace30.Lattice
import Unified.Laplace30.Decreasing

/-! laplace-order-proof, two separate passages. The lattice input is
pointwise convergence of the actual tested laws. For the correlation
passage W is the observable Z'_v(g) and C is ν(P_v g). -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal
noncomputable section
namespace Unified.Laplace30

def StartConvex (F : State → ℝ) : Prop :=
  ∀ μ ν : State, ∀ a b : ℝ≥0, a + b = 1 →
    F (a • μ + b • ν) ≤ (a:ℝ) * F μ + (b:ℝ) * F ν

def Multiplies (F : State → ℝ) : Prop := ∀ μ ν, F μ * F ν ≤ F (μ+ν)

def cells (A : ℤ → Set ℝ) (l : ℝ) (μ : State) : Lattice.Profile :=
  fun i => (μ (A i) : ℝ) / l

theorem cells_add (A : ℤ → Set ℝ) (l : ℝ) (μ ν : State) :
    cells A l (μ+ν) = cells A l μ + cells A l ν := by
  funext i
  simp only [cells,FunLike.coe_add,Pi.add_apply,NNReal.coe_add,add_div]

theorem cells_smul (A : ℤ → Set ℝ) (l : ℝ) (a : ℝ≥0) (μ : State) :
    cells A l (a • μ) = (a:ℝ) • cells A l μ := by
  funext i
  simp only [cells,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,NNReal.coe_mul,mul_div_assoc]

theorem laplace_order_from_cells (P : Terminal) (f : ℝ → ℝ)
    (D : ℕ → Finset ℤ) (A : ℕ → ℤ → Set ℝ) (l : ℕ → ℝ) (hl : ∀ n, 0 < l n)
    (F : ℕ → Lattice.Profile → ℝ) (hc : ∀ n, Lattice.Conditions (D n) (F n))
    (hpass : ∀ μ, Tendsto (fun n => F n (cells (A n) (l n) μ))
      atTop (𝓝 (value P f μ))) :
    StartConvex (value P f) ∧ Multiplies (value P f) := by
  have hcone (n) (μ : State) : cells (A n) (l n) μ ∈ Lattice.cone (D n) :=
    fun i _ => div_nonneg (NNReal.coe_nonneg _) (hl n).le
  constructor
  · intro μ ν a b hab
    have hs : (a:ℝ) + (b:ℝ) = 1 := by exact_mod_cast hab
    refine le_of_tendsto_of_tendsto' (hpass _) (((hpass μ).const_mul (a:ℝ)).add
      ((hpass ν).const_mul (b:ℝ))) ?_
    intro n
    rw [cells_add,cells_smul,cells_smul]
    exact (hc n).1.2 (hcone n μ) (hcone n ν) a.coe_nonneg b.coe_nonneg hs
  · intro μ ν
    refine le_of_tendsto_of_tendsto' ((hpass μ).mul (hpass ν)) (hpass _) ?_
    intro n
    rw [cells_add]
    exact (hc n).2 _ (hcone n μ) _ (hcone n ν)

theorem order_test_limit {P : Terminal} {f : ℝ → ℝ} {L : ℝ}
    (hp : ∀ μ, IsProbabilityMeasure (P μ)) (hf : Test f L) (g : ℕ → ℝ → ℝ)
    (hg : ∀ n, Test (g n) L)
    (ht : ∀ μ, ∀ᵐ η ∂P μ, ∀ᵐ y ∂η.toMeasure, Tendsto (fun n => g n y) atTop (𝓝 (f y)))
    (h : ∀ n, StartConvex (value P (g n)) ∧ Multiplies (value P (g n))) :
    StartConvex (value P f) ∧ Multiplies (value P f) := by
  have hlim (μ : State) : Tendsto (fun n => value P (g n) μ) atTop (𝓝 (value P f μ)) := by
    letI := hp μ
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => ((hg n).payoff_int _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with η
      rw [payoff,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hg n).payoff_le _
    · filter_upwards [ht μ] with η hη
      have ha : Tendsto (fun n => obs (g n) η) atTop (𝓝 (obs f η)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => L)
          (fun n => (hg n).measurable.aestronglyMeasurable) (integrable_const _) ?_ hη
        intro n
        filter_upwards with y
        rw [Real.norm_of_nonneg ((hg n).nonneg _)]
        exact (hg n).bound _
      exact (Real.continuous_exp.tendsto _).comp ha.neg
  constructor
  · intro μ ν a b hab
    exact le_of_tendsto_of_tendsto' (hlim _) (((hlim μ).const_mul (a:ℝ)).add
      ((hlim ν).const_mul (b:ℝ))) (fun n => (h n).1 μ ν a b hab)
  · intro μ ν
    exact le_of_tendsto_of_tendsto' ((hlim μ).mul (hlim ν)) (hlim _) (fun n => (h n).2 μ ν)

section Borel

open SHEUnified.Group12
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def weightedLower (P : Measure Ω) (Y : Ω → State) (W : Ω → ℝ) : Measure State :=
  (P.withDensity (fun ω => ENNReal.ofReal (W ω))).map Y

theorem weightedLower_integral {Y : Ω → State} {W : Ω → ℝ}
    (hY : Measurable Y) (hw : Measurable W) (hn : 0 ≤ᵐ[P] W)
    {g : State → ℝ} (hg : Measurable g) :
    (∫ η, g η ∂weightedLower P Y W) = ∫ ω, W ω * g (Y ω) ∂P := by
  unfold weightedLower
  rw [integral_map hY.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with ω h
  rw [ENNReal.toReal_ofReal h,smul_eq_mul]

/-- Extension in the decreasing test, on the original lower state. Inner
regularity follows from the countable family of tail controls in StateTight. -/
theorem laplace_order_borel {Y : Ω → State} {W : Ω → ℝ} {C : ℝ}
    (hY : Measurable Y) (hw : Measurable W) (hn : 0 ≤ᵐ[P] W)
    (hi : Integrable W P) (hc : 0 ≤ C)
    (h : ∀ g : State → ℝ, Continuous g → (∀ η, 0 ≤ g η) → (∃ B, ∀ η, g η ≤ B) →
      downTest g → (∫ ω, W ω * g (Y ω) ∂P) ≤ C * ∫ ω, g (Y ω) ∂P)
    (g : State → ℝ) (mg : Measurable g) (ng : ∀ η, 0 ≤ g η)
    (bg : ∃ B, ∀ η, g η ≤ B) (dg : downTest g) :
    (∫ ω, W ω * g (Y ω) ∂P) ≤ C * ∫ ω, g (Y ω) ∂P := by
  letI := Theory15.stateBorel
  let L := weightedLower P Y W
  let R := C.toNNReal • P.map Y
  letI : IsFiniteMeasure L := by
    letI := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
    unfold L weightedLower
    infer_instance
  letI : IsFiniteMeasure R := by unfold R; infer_instance
  letI := state_inner L
  letI := state_inner R
  have er (f : State → ℝ) (mf : Measurable f) :
      (∫ η, f η ∂R) = C * ∫ ω, f (Y ω) ∂P := by
    unfold R
    rw [integral_smul_nnreal_measure,NNReal.smul_def,Real.coe_toNNReal C hc,smul_eq_mul,
      integral_map hY.aemeasurable mf.aestronglyMeasurable]
  have test : ∀ f : State → ℝ, Continuous f → (∀ η, 0 ≤ f η) → (∃ B, ∀ η, f η ≤ B) →
      downTest f → (∫ η, f η ∂L) ≤ ∫ η, f η ∂R := by
    intro f cf nf bf df
    rw [er f cf.measurable]
    exact (weightedLower_integral hY hw hn cf.measurable).trans_le (h f cf nf bf df)
  rw [← weightedLower_integral hY hw hn mg,← er g mg]
  exact Order.decreasing_borel (L := L) (R := R) separating test g mg ng bg dg

end Borel
end Unified.Laplace30
