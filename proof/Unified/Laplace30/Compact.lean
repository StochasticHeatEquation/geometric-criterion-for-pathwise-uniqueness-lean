import Unified.Laplace30.Terminal
import Unified.Laplace30.G19Global

/-! compact-laplace-loss-proof. The sole limiting-law input here is the
terminal mass marginal of regularization-limit for a convergent sequence
of starts. Neither a Laplace loss nor a survival inequality is an input. -/

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

open Unified.Local17.Physical
universe u

/-- The one-time consequence required from the L11 regularization theorem.
P n μ is the actual terminal law at v with the nth ordinary coefficient. -/
def PowerLimit (P : ℕ → Terminal) (α γ v : ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (μ : ℕ → State) (ν : State),
    Tendsto μ atTop (𝓝 ν) →
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (_ : G.IsRightContinuous) (_ : G.IsComplete Q)
      (X : Paths.Process Ω) (z : Paths.Field Ω) (K : Law),
      Theory15.BoundaryPower Q G ν X z K α γ ∧ Measurable (X v.toNNReal) ∧
      ∀ g : ℝ →ᵇ ℝ, Tendsto
        (fun j => ∫ η, g (mass η) ∂P (φ (ψ j)) (μ (ψ j))) atTop
        (𝓝 (∫ ω, g (mass (X v.toNNReal ω)) ∂Q))

theorem mass_loss_le_survival {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (X : Ω → State) (hX : Measurable X) (L : ℝ) :
    1 - (∫ ω, massPayoff L (mass (X ω)) ∂Q) ≤
      Q.real {ω | 0 < (X ω).toMeasure univ} := by
  letI := Theory15.stateBorel
  let B := {ω | 0 < (X ω).toMeasure univ}
  have hm : MeasurableSet B := measurableSet_lt measurable_const
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtypeVal.comp hX))
  let g := fun ω => massPayoff L (mass (X ω))
  have hi : Integrable g Q :=
    .of_bound (((massPayoff L).continuous.comp mass_cont).measurable.comp hX).aestronglyMeasurable
      ‖massPayoff L‖ (ae_of_all _ fun _ => (massPayoff L).norm_coe_le_norm _)
  have hle : ∀ ω, 1 - g ω ≤ B.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    by_cases hb : ω ∈ B
    · rw [indicator_of_mem hb]
      exact sub_le_self _ (Real.exp_pos _).le
    · have hz : (X ω).toMeasure univ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hb)
      have hz' : mass (X ω) = 0 := by simp [mass, Measure.real, hz]
      rw [indicator_of_notMem hb]
      simp [g, massPayoff, hz']
  have h := integral_mono ((integrable_const (1:ℝ)).sub hi)
    ((integrable_const (1:ℝ)).indicator hm) hle
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) hi, integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at h
  simpa [g, B] using h

theorem compact_laplace_loss {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ), 0 < v →
      ∀ (P : ℕ → Terminal), (∀ n μ, IsProbabilityMeasure (P n μ)) →
      PowerLimit.{u} P α γ v →
      ∀ (K : Set ℝ), IsCompact K → ∀ (L ε : ℝ), 0 < ε →
        ∀ᶠ n in atTop, ∀ μ : State, μ Kᶜ = 0 →
          mass μ ≤ v ^ (powerIndex α γ + 1/2) → ∀ f, Test f L →
          1 - value (P n) f μ ≤ C * v ^ (-(powerIndex α γ + 1/2)) * mass μ + ε := by
  obtain ⟨C,hC,hs⟩ := SHEUnified.Group19.power_survival.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro v hv P hp hlim K hK L ε hε
  letI := Theory15.stateSecondCountable
  let a := powerIndex α γ + 1/2
  let c := C * v^(-a)
  let S := {μ : State | μ.mass ≤ (v^a).toNNReal ∧ μ Kᶜ = 0}
  have hc : IsCompact S := isCompact_setOfPred_finiteMeasure_le_of_isCompact _ hK
  have hmain : ∀ᶠ n in atTop, ∀ μ ∈ S,
      1 - (∫ η, massPayoff L (mass η) ∂P n μ) ≤ c * mass μ + ε := by
    by_contra hbad
    have hf : ∃ᶠ n in atTop, ∃ μ ∈ S,
        c * mass μ + ε < 1 - (∫ η, massPayoff L (mass η) ∂P n μ) := by
      intro H
      apply hbad
      filter_upwards [H] with n hn μ hμ
      exact le_of_not_gt fun h => hn ⟨μ,hμ,h⟩
    obtain ⟨φ,hφ,hfailure⟩ := extraction_of_frequently_atTop hf
    choose μ hμ hfail using hfailure
    obtain ⟨ν,_,σ,hσ,hconv⟩ := hc.tendsto_subseq hμ
    obtain ⟨ψ,hψ,Ω,m,Q,pr,G,rc,ic,X,z,A,sol,hX,ht⟩ :=
      hlim (φ ∘ σ) (hφ.comp hσ) (μ ∘ σ) ν hconv
    letI : MeasurableSpace Ω := m
    letI : IsProbabilityMeasure Q := pr
    letI : G.IsRightContinuous := rc
    letI : G.IsComplete Q := ic
    have hm := (mass_cont.tendsto ν).comp (hconv.comp hψ.tendsto_atTop)
    have hint := ht (massPayoff L)
    have hle := le_of_tendsto_of_tendsto' ((hm.const_mul c).add_const ε)
      (hint.const_sub 1) (fun j => (hfail (σ (ψ j))).le)
    have hup := (mass_loss_le_survival Q _ hX L).trans (hs sol v hv)
    have hin : c * mass ν + ε ≤ c * mass ν := hle.trans hup
    exact (not_le.mpr (lt_add_of_pos_right _ hε)) hin
  filter_upwards [hmain] with n hn μ hk hm f htest
  have hmem : μ ∈ S := by
    refine ⟨?_,hk⟩
    rw [mass_eq] at hm
    exact (Real.le_toNNReal_iff_coe_le (by positivity : 0 ≤ v^a)).mpr hm
  letI := hp n μ
  exact (sub_le_sub_left (htest.value_ge_mass (P n) μ) 1).trans (hn μ hmem)

end Unified.Laplace30
