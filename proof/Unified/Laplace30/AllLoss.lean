import Unified.Laplace30.CompactWhole
import Unified.Laplace30.DeltaHeat

/-! Uniform one-start Laplace loss on all finite measures. A B106
coupling replaces the finite-lattice product inequality in truncation. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1650000

theorem heat_outside {v b : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ) (μ : State)
    (K : Set ℝ) (hk : MeasurableSet K) (ht : ∀ x ∉ K, smooth v f x ≤ b) :
    (∫ x, smooth v f x ∂(μ.restrict Kᶜ).toMeasure) ≤ b * mass μ := by
  let ν := μ.restrict Kᶜ
  by_cases hint : Integrable (smooth v f) ν.toMeasure
  · have hle : smooth v f ≤ᵐ[ν.toMeasure] (fun _ => b) := by
      filter_upwards [ae_restrict_mem (μ := μ.toMeasure) hk.compl] with x hx using ht x hx
    refine (integral_mono_ae hint (integrable_const _) hle).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (mass_restrict_le μ Kᶜ) hb
  · rw [integral_undef hint]
    exact mul_nonneg hb (mass_nonneg _)

theorem all_start_loss_B106 {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ ν : State,
        1 - value P f ν ≤ C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨C,hC,H⟩ := compact_laplace_loss_whole.{u} ha hg
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro T ht S L hS hdec ε hε
  let a := powerIndex α γ + 1/2
  have hv : 0 < (T:ℝ) := NNReal.coe_pos.mpr ht
  let b := ε / 2 / (T:ℝ)^a
  have hpos : 0 < (T:ℝ)^a := by positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨R,hR⟩ := smooth_decay hv hS hdec b hb
  let K := Icc (-R) R
  obtain ⟨ξ₀,M,hξ₀,hM,hl⟩ := H T ht K isCompact_Icc L (ε/2) (half_pos hε)
  refine ⟨ξ₀,M,hξ₀,hM,?_⟩
  intro r hξ hr P hs f hf ν
  have test := hS f hf
  by_cases hν : mass ν ≤ (T:ℝ)^a
  · obtain ⟨Ω,m,Q,ip,F,iF,jF,D,X,u,hx,law⟩ := hs ν
    let _ := m
    let _ := ip
    let _ := iF
    let _ := jF
    obtain ⟨Y,w,hy,_⟩ := all_starts_B106 D r ok (ν.restrict K)
    have hk : (ν.restrict K) Kᶜ = 0 := by
      rw [FiniteMeasure.restrict_apply _ _ measurableSet_Icc.compl]
      simp [K]
    have hz := (mass_restrict_le ν K).trans hν
    rw [mass_eq] at hz
    have hc := hl r hξ hr Ω Q F D _ hk hz Y w hy f test.measurable test.nonneg test.bound
    have he : ν.restrict K + ν.restrict Kᶜ = ν := by
      apply Subtype.ext
      exact Measure.restrict_add_restrict_compl measurableSet_Icc
    have hx' : SchemePath D r.scheme γ (ν.restrict K + ν.restrict Kᶜ) X u := by
      rw [he]
      exact hx
    have hext := (delta_heat_B106 ok hx' hy ht test).2.trans
      (heat_outside hb.le f ν K measurableSet_Icc
        (fun x h => hR f hf x (le_of_not_ge fun h' => h (abs_le.mp h'))))
    have hcost : C * (T:ℝ)^(-a) * mass (ν.restrict K) ≤
        max 1 C * (T:ℝ)^(-a) * mass ν :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (mass_restrict_le ν K) (mass_nonneg _) (by positivity)
    have htail : b * mass ν ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left hν hb.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
    have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
    have mp : Measurable (payoff f) := test.obs_meas.neg.exp
    rw [value,law,integral_map mx.aemeasurable mp.aestronglyMeasurable]
    rw [←mass_eq] at hc
    change 1 - (∫ ω, payoff f (Y T ω) ∂Q) ≤ C * (T:ℝ)^(-a) * mass (ν.restrict K) + ε/2 at hc
    linarith
  · have hlarge : 1 ≤ (T:ℝ)^(-a) * mass ν := by
      rw [Real.rpow_neg hv.le, inv_mul_eq_div]
      exact (one_le_div hpos).mpr (le_of_not_ge hν)
    rw [mul_assoc]
    have h₁ := one_le_mul_of_one_le_of_one_le (le_max_left (1:ℝ) C) hlarge
    linarith [value_nn P f ν]

end Unified.Laplace30
