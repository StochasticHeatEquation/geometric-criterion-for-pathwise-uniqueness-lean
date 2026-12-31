import Unified.Laplace30.ProductScope

/-! A version for Strong.Fixed and the exact deterministic ordinary
realization function used by the L27 reader. At a fixed regularization,
only continuous compact tests and starts with a common compact support
remain in SmallProduct. No product bound is used for large increments. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1500000
variable {α γ L M : ℝ} {P : Terminal} {r : Regularization α}
    {T : ℝ≥0} {f : ℝ → ℝ}

theorem SmallProduct.extend_test (hp : SmallProduct P L M)
    (hs : SchemeTerminal.{u} r γ T P) (ok : RootAux.Admissible α γ)
    (hT : 0 < T) (hf : Test f L) (μ ν : State) (hn : mass ν < M) :
    value P f μ * value P f ν ≤ value P f (μ+ν) := by
  obtain ⟨g,test,h⟩ := hf.spatial_approx
  have hg := fun n => (test n).1
  have ht := (hs.mean hT).null_transfer h
  have hlim (μ : State) : Tendsto (fun n => value P (g n) μ) atTop (𝓝 (value P f μ)) := by
    let _ := hs.prob μ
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
  exact le_of_tendsto_of_tendsto' ((hlim μ).mul (hlim ν)) (hlim _) (fun n =>
    hp.extend_starts hs ok hT (hg n) (test n).2.1 (test n).2.2 μ ν hn)

def ofFixed (B : Strong.Fixed α) : Regularization α :=
  ⟨B.ξ,B.pos,B.A,B.interval,B.bounded,B.full⟩

theorem realized_fixed {Ω : Type u} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    [F.IsComplete Q] [F.IsRightContinuous] {D : ClockRoot.Driver Q F α}
    {B : Strong.Fixed α} {K : ℝ≥0 → Terminal}
    (realized : ∀ μ : State, ∃ (X : Paths.Process Ω) (a : Paths.Field Ω),
      SchemePath D B.scheme γ μ X a ∧ ∀ t, Q.map (X t) = K t μ) (T : ℝ≥0) :
    SchemeTerminal.{u} (ofFixed B) γ T (K T) := by
  intro μ
  obtain ⟨X,a,hx,h⟩ := realized μ
  exact ⟨Ω,m,Q,inferInstance,F,inferInstance,inferInstance,D,X,a,hx,(h T).symm⟩

theorem short_actual_fixed (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ B : Strong.Fixed α, B.ξ ≤ ξ₀ → Icc (-R) R ⊆ B.A →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α) (K : ℝ≥0 → Terminal),
      (∀ μ : State, ∃ (X : Paths.Process Ω) (a : Paths.Field Ω),
        SchemePath D B.scheme γ μ X a ∧ ∀ t, Q.map (X t) = K t μ) →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta (K T) f μ ν ∧
        ((mass ν < (T:ℝ)^(powerIndex α γ + 1/2) →
          SmallProduct (K T) L ((T:ℝ)^(powerIndex α γ + 1/2))) →
         delta (K T) f μ ν ≤ value (K T) f μ *
           (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) := by
  obtain ⟨C,hC,H⟩ := short_laplace_reduced.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht S L hS hd ε he
  obtain ⟨ξ₀,R,hξ₀,hR,h⟩ := H T ht S L hS hd ε he
  refine ⟨ξ₀,R,hξ₀,hR,?_⟩
  intro B hξ hD Ω m Q ip F iF jF D K realized f hf μ ν
  have hs := realized_fixed realized T
  obtain ⟨h₁,h₂⟩ := h (ofFixed B) hξ hD _ hs f hf μ ν
  refine ⟨h₁,?_⟩
  intro hp
  let a := powerIndex α γ + 1/2
  by_cases hn : mass ν < (T:ℝ)^a
  · exact h₂ ((hp hn).extend_test hs ⟨ha.1,ha.2,hg.1,hg.2⟩ ht (hS f hf) μ ν hn)
  · have hv := NNReal.coe_pos.mpr ht
    have hh : 1 ≤ (T:ℝ)^(-a) * mass ν := by
      rw [Real.rpow_neg hv.le,inv_mul_eq_div]
      exact (one_le_div (by positivity)).mpr (le_of_not_gt hn)
    have h' : 1 ≤ C * (T:ℝ)^(-a) * mass ν + ε := by
      rw [mul_assoc]
      exact (one_le_mul_of_one_le_of_one_le hC hh).trans (le_add_of_nonneg_right he.le)
    exact (sub_le_self _ (value_nn _ _ _)).trans
      (le_mul_of_one_le_right (value_nn _ _ _) h')

end Unified.Laplace30
