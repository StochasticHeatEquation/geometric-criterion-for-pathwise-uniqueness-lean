import Unified.HolderEvent
import Unified.HolderDrivers

/-! Uniform Hölder estimates at arbitrary finite stopping times. The same
exponent and constant work for all starting times, localized events and
random starts at the given coefficient, mass cap, radius and delay. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Regular
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {ξ : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    {t : ℝ≥0} {γ : ℝ} {b : Stable.Index} {L n : ℕ} {ζ : ℝ} {R : ℝ≥0}

def StoppedHolder (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (t : ℝ≥0) (L n : ℕ) (ζ : ℝ) (R : ℝ≥0) : Prop :=
  ∀ {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (B : Set Ω), MeasurableSet[hτ.measurableSpace] B →
    (∀ ω ∈ B, (X (τ ω) ω).mass ≤ (L : ℝ≥0)) →
    (∫⁻ ω in B, holderSize n ζ (recoveredProfile (X (τ ω+t) ω)) ∂P) ≤ R * P B

theorem conditional_of_stopped
    (h : ∀ L n, ∃ ζ R, 0 < ζ ∧ StoppedHolder P F X t L n ζ R) :
    ConditionalHolder P F X t := by
  intro L n
  obtain ⟨ζ,R,hζ,hr⟩ := h L n
  refine ⟨ζ,R,hζ,fun s B hB => hr (τ:=fun _ => s) (isStoppingTime_const F s) B ?_⟩
  rwa [IsStoppingTime.measurableSpace_const]

theorem StoppedHolder.ae_finite [F.IsComplete P] (h : StoppedHolder P F X t L n ζ R)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hf : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (B : Set Ω) (hB : MeasurableSet[hσ.measurableSpace] B)
    (hm : ∀ᵐ ω ∂P.restrict B, (X (finiteVersion σ ω) ω).mass ≤ (L : ℝ≥0)) :
    (∫⁻ ω in B, holderSize n ζ (recoveredProfile (X (finiteVersion σ ω+t) ω)) ∂P) ≤ R * P B := by
  let E := {ω | (X (finiteVersion σ ω) ω).mass ≤ (L : ℝ≥0)}
  have he : B =ᵐ[P] B ∩ E := by
    have hh := (ae_restrict_iff' (hσ.measurableSpace_le _ hB)).mp hm
    filter_upwards [hh] with ω hw
    exact ⟨fun h => ⟨h,hw h⟩,fun h => h.1⟩
  have hτ := finiteVersion_stop hσ hf
  have hb : MeasurableSet[filtration hτ 0] B := by
    rw [zero]
    exact (finiteVersion_space hσ hf) ▸ hB
  have hb' : MeasurableSet[filtration hτ 0] (B ∩ E) :=
    Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) hb he.symm
  rw [zero] at hb'
  rw [Measure.restrict_congr_set he, measure_congr he]
  exact h hτ _ hb' fun _ hw => hw.2

theorem white_holder_uniform (P : Measure Ω) [IsProbabilityMeasure P]
    (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1) (ht : 0 < t) (L n : ℕ) :
    ∃ ζ R, 0 < ζ ∧ ∀ {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {W : WhiteNoise P F} {ξ : Ω → FiniteMeasure ℝ}
      {X : Paths.Process Ω} {u : Paths.Field Ω},
      WhiteStart W γ ξ X u → StoppedHolder P F X t L n ζ R := by
  obtain ⟨hq,H,hH,hH',hβ⟩ := white_exponents hg
  obtain ⟨C,hC,hc⟩ := white_cond_estimates hg ht hH hH'
  obtain ⟨ζ,R,hζ,hr⟩ := uniform_event P ht (by norm_num : (1:ℝ) < 2) le_rfl
    (by norm_num) le_rfl hq hH hH' hβ hC L n
  refine ⟨ζ,R,hζ,?_⟩
  intro F _ _ W ξ X u h τ hτ B hB hL
  have he := WhiteStart.restart hτ h
  have hb : MeasurableSet[filtration hτ 0] B := by rwa [zero]
  exact hr he.1.paths he.2 (square_budget he.1) (hc he.1) B hb hL

theorem jump_holder_uniform (P : Measure Ω) [IsProbabilityMeasure P]
    (hg : 1 / b.val ≤ γ ∧ γ < 1) (ht : 0 < t) (L n : ℕ) :
    ∃ ζ R, 0 < ζ ∧ ∀ {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {N : Stable.MarkedPRM b P F} {ξ : Ω → FiniteMeasure ℝ}
      {X : Paths.Process Ω} {u : Paths.Field Ω},
      JumpStart N γ ξ X u → StoppedHolder P F X t L n ζ R := by
  obtain ⟨_,q,H,hq,hjq,hqa,hH,hH',hβ⟩ := stable_exponents b hg
  obtain ⟨r,hqr,hra⟩ := exists_between hqa
  have hj : 1 ≤ b.val * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans b.property.1)).mp hg.1
  obtain ⟨C,hC,hc⟩ := jump_cond_estimates (H:=H) t hg (hq.trans hqr.le) hra
  obtain ⟨ζ,R,hζ,hr⟩ := uniform_event P ht b.property.1 b.property.2.le hj
    ((hjq.trans hqa.le).trans b.property.2.le) (hjq.trans_lt hqr) hH hH'
    (hβ.trans (mul_lt_mul_of_pos_left hqr hH)) hC L n
  refine ⟨ζ,R,hζ,?_⟩
  intro F _ _ N ξ X u h τ hτ B hB hL
  have he := JumpStart.restart hτ h
  have hb : MeasurableSet[filtration hτ 0] B := by rwa [zero]
  exact hr he.1.paths he.2 he.1.global_clock (hc he.1) B hb hL

end Unified.Shift
