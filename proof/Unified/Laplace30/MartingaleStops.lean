import Unified.Laplace30.RawStops

/-! The only stochastic property used after a pathwise variation
localization is the martingale property of the centeredStop payoff. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ e K R η δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : State}


def centeredStop (T : ℝ≥0) (δ A : ℝ) (z g : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  let s := (T:ℝ)+δ-(min t T : ℝ≥0)
  z s ω - A - ∫ v in Ioc s ((T:ℝ)+δ), g v ω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stopped_decomposition {A : ℝ} {z g : ℝ → Ω → ℝ}
    (m : AEStronglyMeasurable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P))
    (bd : ∃ C : ℝ, ∀ᵐ ω ∂P, IntegrableOn (fun v => g v ω) (Ioc δ ((T:ℝ)+δ)) ∧
      (∫ v in Ioc δ ((T:ℝ)+δ), |g v ω|) ≤ C)
    (init : ∀ᵐ ω ∂P, z ((T:ℝ)+δ) ω = A)
    (mart : Martingale (centeredStop T δ A z g) F P) :
    OrdinaryDecomposition P δ ((T:ℝ)+δ) A z g := by
  obtain ⟨C,hC⟩ := bd
  have hi : Integrable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P) := by
    refine (integrable_prod_iff' m).mpr ⟨hC.mono (fun _ h => h.1),?_⟩
    refine (integrable_const C).mono' (m.prod_swap.norm.integral_prod_right') ?_
    filter_upwards [hC] with ω hw
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hw.2
  have heart (s : ℝ) (hs : s ∈ Icc δ ((T:ℝ)+δ)) :
      ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
        ∀ᵐ ω ∂P, z s ω = A + M ω + ∫ t in Ioc s ((T:ℝ)+δ), g t ω := by
    let t := ((T:ℝ)+δ-s).toNNReal
    have ht : (t:ℝ) = (T:ℝ)+δ-s := Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)
    have hle : t ≤ T := NNReal.coe_le_coe.mp (by linarith [hs.1])
    refine ⟨_,mart.integrable t,?_,?_⟩
    · have em := mart.setIntegral_eq (show 0 ≤ t from bot_le) MeasurableSet.univ
      rw [setIntegral_univ,setIntegral_univ] at em
      rw [←em]
      have h0 : centeredStop T δ A z g 0 =ᵐ[P] fun _ => 0 := by
        filter_upwards [init] with ω hω
        simp [centeredStop,hω]
      rw [integral_congr_ae h0,integral_zero]
    · filter_upwards with ω
      unfold centeredStop
      rw [min_eq_left hle,ht,sub_sub_cancel]
      ring
  refine ⟨hi,?_,heart⟩
  intro s hs
  obtain ⟨M,hM,_,hm⟩ := heart s hs
  have sub : Ioc s ((T:ℝ)+δ) ⊆ Ioc δ ((T:ℝ)+δ) := fun _ h => ⟨hs.1.trans_lt h.1,h.2⟩
  have hi' : Integrable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Ioc s ((T:ℝ)+δ))).prod P) :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl)
  exact (integrable_congr hm).mpr (((integrable_const A).add hM).add hi'.integral_prod_right)

end Unified.Laplace30.Coarse
