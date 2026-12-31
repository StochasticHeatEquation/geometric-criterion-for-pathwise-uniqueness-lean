import Unified.Laplace30.LawInputs
import Unified.Laplace30.Biased
import Unified.Local18.OrderedHeat
import Unified.Local18.JumpOrder
import Unified.Local16.MeanMeasure

/-! The two Borel passages are taken in the correct order. First fix
the spatial test, then compare two finite mean measures on the real line.
The last two lemmas identify the actual nonnegative difference process
and the constant test needed by the mass bias. -/

open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open SHEUnified.Group12
open Unified.Local16 Unified.Local18 Unified.Local18.Focus
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

local instance : BorelSpace State := Theory15.stateBorel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → State} {b : Ω → ℝ} {B : ℝ}

theorem one_obs (μ : State) : obs (fun _ => 1) μ = mass μ := by
  rw [obs,integral_const,smul_eq_mul,mul_one]
  rfl

private theorem weighted_test {f : ℝ → ℝ} {L : ℝ} (hf : Test f L)
    (mZ : Measurable Z) (mb : Measurable b) (hn : ∀ ω, 0 ≤ b ω) (hb : ∀ ω, b ω ≤ B)
    (hi : Integrable (fun ω => obs f (Z ω)) P) :
    Integrable (fun ω => obs f (Z ω)) (tilted P b) ∧
    (∫ ω, obs f (Z ω) ∂tilted P b) = ∫ ω, obs f (Z ω) * b ω ∂P := by
  have ht : ∀ᵐ ω ∂P, ENNReal.ofReal (b ω) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ib : Integrable (fun ω => obs f (Z ω) * b ω) P :=
    hi.mul_bdd mb.aestronglyMeasurable (ae_of_all _ fun ω =>
      (Real.norm_of_nonneg (hn ω)).le.trans (hb ω))
  have e (ω : Ω) : (ENNReal.ofReal (b ω)).toReal • obs f (Z ω) = obs f (Z ω) * b ω := by
    rw [ENNReal.toReal_ofReal (hn ω),smul_eq_mul,mul_comm]
  unfold tilted
  rw [integrable_withDensity_iff_integrable_smul' mb.ennreal_ofReal ht,
    integral_withDensity_eq_integral_toReal_smul mb.ennreal_ofReal ht]
  simp_rw [e]
  exact ⟨ib,trivial⟩

/-- Extension of the spatial test using only the integrable mass of Z
and the nonnegative bounded weight b. -/
theorem spatial_order_borel
    (mZ : Measurable Z) (mb : Measurable b) (hn : ∀ ω, 0 ≤ b ω) (hb : ∀ ω, b ω ≤ B)
    (hi : ∀ f L, Test f L → Integrable (fun ω => obs f (Z ω)) P)
    (h : ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) →
      (∫ ω, obs g (Z ω) * b ω ∂P) ≤ (∫ ω, obs g (Z ω) ∂P) * (∫ ω, b ω ∂P))
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    (∫ ω, obs f (Z ω) * b ω ∂P) ≤ (∫ ω, obs f (Z ω) ∂P) * (∫ ω, b ω ∂P) := by
  let Q := tilted P b
  have t1 : Test (fun _ => 1) 1 := ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  have im : Integrable (fun ω => ((Z ω).mass:ℝ)) P := by
    simpa only [one_obs,mass_eq] using hi _ _ t1
  have iq : Integrable (fun ω => ((Z ω).mass:ℝ)) Q := by
    simpa only [one_obs,mass_eq,Q] using (weighted_test t1 mZ mb hn hb (hi _ _ t1)).1
  letI : IsFiniteMeasure (meanMeasure P Z) := mean_finite mZ im
  letI : IsFiniteMeasure (meanMeasure Q Z) := mean_finite mZ iq
  let c := ∫ ω, b ω ∂P
  have hc : 0 ≤ c := integral_nonneg hn
  let A : State := ⟨meanMeasure Q Z, inferInstance⟩
  let D : State := ⟨c.toNNReal • meanMeasure P Z, inferInstance⟩
  have left {g : ℝ → ℝ} {M : ℝ} (hg : Test g M) :
      (∫ x, g x ∂A.toMeasure) = ∫ ω, obs g (Z ω) * b ω ∂P := by
    obtain ⟨ii,ee⟩ := weighted_test hg mZ mb hn hb (hi _ _ hg)
    exact (mean_integral (P := Q) mZ hg.measurable hg.nonneg
      (fun x => (Real.norm_of_nonneg (hg.nonneg x)).le.trans (hg.bound x)) ii).trans ee
  have right {g : ℝ → ℝ} {M : ℝ} (hg : Test g M) :
      (∫ x, g x ∂D.toMeasure) = (∫ ω, obs g (Z ω) ∂P) * c := by
    change (∫ x, g x ∂(c.toNNReal • meanMeasure P Z)) = _
    rw [integral_smul_nnreal_measure,NNReal.smul_def,Real.coe_toNNReal _ hc,smul_eq_mul,mul_comm]
    exact congrArg (fun a => a*c) (mean_integral mZ hg.measurable hg.nonneg
      (fun x => (Real.norm_of_nonneg (hg.nonneg x)).le.trans (hg.bound x)) (hi _ _ hg))
  have had : A.toMeasure ≤ D.toMeasure := by
    apply Local18.Jumps.measure_order_test
    intro g ng
    have tg : Test g ‖g‖ := ⟨g.continuous.measurable, ng, fun x =>
      (Real.norm_of_nonneg (ng x)).symm.le.trans (g.norm_coe_le_norm x)⟩
    exact (left tg).trans_le ((h g ng).trans_eq (right tg).symm)
  exact (left hf).symm.trans_le ((integral_mono_measure had
    (ae_of_all _ hf.nonneg) (hf.int D)).trans_eq (right hf))

def ContinuousCorrelation (P : Measure Ω) (Z Y : Ω → State) : Prop :=
  ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) →
    ∀ ψ : State → ℝ, Continuous ψ → (∀ η, 0 ≤ ψ η) →
      (∃ B, ∀ η, ψ η ≤ B) → downTest ψ →
    (∫ ω, obs g (Z ω) * ψ (Y ω) ∂P) ≤
      (∫ ω, obs g (Z ω) ∂P) * ∫ ω, ψ (Y ω) ∂P

theorem both_borel (mZ : Measurable Z) (mY : Measurable Y)
    (hi : ∀ f L, Test f L → Integrable (fun ω => obs f (Z ω)) P)
    (h : ContinuousCorrelation P Z Y)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L)
    {ψ : State → ℝ} (mψ : Measurable ψ) (nψ : ∀ η, 0 ≤ ψ η)
    (bψ : ∀ η, ψ η ≤ B) (dψ : downTest ψ) :
    (∫ ω, obs f (Z ω) * ψ (Y ω) ∂P) ≤
      (∫ ω, obs f (Z ω) ∂P) * ∫ ω, ψ (Y ω) ∂P := by
  refine spatial_order_borel mZ (mψ.comp mY) (fun ω => nψ _)
    (fun ω => bψ _) hi ?_ hf
  intro g ng
  have tg : Test g ‖g‖ := ⟨g.continuous.measurable,ng,fun x =>
    (Real.norm_of_nonneg (ng x)).symm.le.trans (g.norm_coe_le_norm x)⟩
  exact laplace_order_borel mY (tg.obs_meas.comp mZ)
    (ae_of_all _ fun ω => tg.obs_nn _) (hi _ _ tg)
    (integral_nonneg fun ω => tg.obs_nn _) (h g ng) ψ mψ nψ ⟨B,bψ⟩ dψ

theorem ordered_correlation {μ₀ ν : State} {X Y : Paths.Process Ω}
    (hx : HeatLaw P (μ₀ + ν) X) (hy : HeatLaw P μ₀ Y)
    (ord : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    {T : ℝ≥0} (ht : 0 < T)
    (h : ContinuousCorrelation P (fun ω => variationState (X T ω) (Y T ω)) (Y T))
    {g : ℝ → ℝ} {M : ℝ} (hg : Test g M)
    {ψ : State → ℝ} (mψ : Measurable ψ) (nψ : ∀ η, 0 ≤ ψ η)
    (bψ : ∀ η, ψ η ≤ B) (dψ : downTest ψ) :
    (∫ ω, obs g (variationState (X T ω) (Y T ω)) * ψ (Y T ω) ∂P) ≤
      (∫ x, smooth T g x ∂ν.toMeasure) * ∫ ω, ψ (Y T ω) ∂P := by
  have hz := ordered_heat_law hx hy (by
    rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl) ord
  have e : variationState (μ₀+ν) μ₀ = ν := variation_of_sum (by
    rw [FiniteMeasure.toMeasure_add,add_comm])
  rw [e] at hz
  refine (both_borel (hz T ht).1 (hy T ht).1
    (fun _ _ hf => (borel_mean hz ht hf.measurable hf.nonneg hf.bound).1)
    h hg mψ nψ bψ dψ).trans_eq ?_
  have he := (borel_mean hz ht hg.measurable hg.nonneg hg.bound).2
  simp_rw [smooth_original]
  exact congrArg (fun a => a * ∫ ω, ψ (Y T ω) ∂P) he

end Unified.Laplace30
