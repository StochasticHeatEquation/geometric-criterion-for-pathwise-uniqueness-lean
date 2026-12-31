import DS5Start
import Actual.Density

/-! Ordinary deterministic starts. Obtain the terminal L1 convergence
    and the full q estimate directly from the backward maximal bound. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified SheTheorem SHEClosed.Actual DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Peak
set_option maxHeartbeats 560000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {H : ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ} {γ q K w y : ℝ} {t : ℝ≥0}

def Maximal (P : Measure Ω) (F : Filtration ℝ≥0 m) (μ : FiniteMeasure ℝ)
    (Y : Paths.Process Ω) (γ q K : ℝ) : Prop :=
  ∀ t ∈ timeBox, ∀ y : ℝ, ∃ (H : ℝ≥0 → Ω → ℝ) (Z : Ω → ℝ), Martingale H F P ∧
    H 0 =ᵐ[P] (fun _ => HeatStart.evolve μ t y) ∧
    (∀ s < t, H s =ᵐ[P] back Y t y s) ∧
    (∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 (H t ω))) ∧
    (∀ᵐ ω ∂P, ∀ s ≤ t, |H s ω - H 0 ω| ≤ Z ω) ∧
    Integrable (fun ω => (Z ω)^q) P ∧
    ∀ᵐ ω ∂P, P[(fun x => (Z x)^q) | F 0] ω ≤ K * (1+(H 0 ω)^(q*γ))

theorem clock (h : Maximal P F μ Y γ q K) : Clock P F (fun _ => μ) Y γ q K := by
  intro t ht y _
  obtain ⟨H,Z,hm,h0,hb,hl,hz,hi,hk⟩ := h t ht y
  exact ⟨H,Z,hm,h0,hb,hl,hz.mono (fun _ hω => hω t le_rfl),hi,hk⟩

theorem expectation (h : Martingale H F P) (h0 : H 0 =ᵐ[P] fun _ => w) (s : ℝ≥0) :
    (∫ ω, H s ω ∂P) = w := by
  rw [← integral_condExp (F.le 0),integral_congr_ae ((h.condExp_ae_eq (show 0 ≤ s from bot_le)).trans h0),
    integral_const,probReal_univ,one_smul]

theorem growth {z : ℝ} (hz : 0 ≤ z) (hq : 1 ≤ q) : z ≤ 1+z^q := by
  rcases le_total z 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hz _))
  exact (Real.self_le_rpow_of_one_le h hq).trans (le_add_of_nonneg_left zero_le_one)

theorem left_L1 (h : Martingale H F P) (hq : 1 ≤ q)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 (H t ω)))
    (hz : ∀ᵐ ω ∂P, ∀ s ≤ t, |H s ω - H 0 ω| ≤ Z ω)
    (hi : Integrable (fun ω => (Z ω)^q) P) :
    Tendsto (fun s => ∫⁻ ω, ‖H s ω - H t ω‖ₑ ∂P) (𝓝[<] t) (𝓝 0) := by
  let B := fun ω => 2*(1+(Z ω)^q)
  have ib : Integrable B P := ((integrable_const _).add hi).const_mul _
  have he : Tendsto (fun s => ∫⁻ ω, ‖H s ω - H t ω‖ₑ ∂P) (𝓝[<] t)
      (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun ω => ‖B ω‖ₑ) ?_ ?_
      (hasFiniteIntegral_iff_eNorm.mp ib.2).ne ?_
    · exact Eventually.of_forall fun s =>
        ((h.stronglyAdapted.adapted.measurable (i:=s)).sub
          (h.stronglyAdapted.adapted.measurable (i:=t))).eNorm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [hz] with ω hw
      have h1 := abs_le.mp (hw s (mem_Iio.mp hs).le)
      have h2 := abs_le.mp (hw t le_rfl)
      have h3 := growth ((abs_nonneg _).trans (hw t le_rfl)) hq
      rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((abs_le.mpr (show -B ω ≤ H s ω - H t ω ∧
        H s ω - H t ω ≤ B ω from by unfold B; constructor <;> linarith)).trans (le_abs_self _))
    · filter_upwards [hl] with ω hw
      simpa using (hw.sub_const (H t ω)).eNorm
  simpa only [lintegral_zero] using he

theorem moment (h : Martingale H F P) (hq : 1 ≤ q) (hk : 0 ≤ K) (hw : 0 ≤ w)
    (h0 : H 0 =ᵐ[P] fun _ => w)
    (hz : ∀ᵐ ω ∂P, |H t ω - H 0 ω| ≤ Z ω)
    (hi : Integrable (fun ω => (Z ω)^q) P)
    (hb : ∀ᵐ ω ∂P, P[(fun x => (Z x)^q) | F 0] ω ≤ K * (1+(H 0 ω)^(q*γ))) :
    eLpNorm (fun ω => H t ω - w) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((2*K)^(1/q:ℝ)*(1+w^γ)) := by
  have qp := zero_lt_one.trans_le hq
  have pos : 0 ≤ 1/q := by positivity
  have z0 := hz.mono (fun _ hω => (abs_nonneg _).trans hω)
  have zn : 0 ≤ᵐ[P] (fun ω => (Z ω)^q) := z0.mono (fun _ hω => Real.rpow_nonneg hω _)
  have ub : (∫ ω, (Z ω)^q ∂P) ≤ K*(1+w^(q*γ)) := by
    have b := integral_mono_ae (μ:=P) (f:=P[(fun ω => Z ω^q) | F 0])
      integrable_condExp (integrable_const (K*(1+w^(q*γ)))) (by
        filter_upwards [hb,h0] with ω hω he using by rwa [he] at hω)
    simpa only [integral_condExp (F.le 0),integral_const,probReal_univ,one_smul] using b
  have hw' := Real.rpow_nonneg hw γ
  have hj : K*(1+w^(q*γ)) ≤ 2*K*(1+w^γ)^q := by
    have i := Real.one_le_rpow (le_add_of_nonneg_right (a:=(1:ℝ)) hw') qp.le
    have j := Real.rpow_le_rpow hw' (le_add_of_nonneg_left zero_le_one) qp.le
    rw [← Real.rpow_mul hw,mul_comm γ q] at j
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add i j) hk]
  have hm : AEStronglyMeasurable (fun ω => H t ω - w) P := ((h.integrable t).sub (integrable_const w)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr qp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal qp.le]
  have a : (∫⁻ ω, ‖H t ω - w‖ₑ ^ q ∂P) ≤ ENNReal.ofReal (2*K*(1+w^γ)^q) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal (ub.trans hj))
    rw [ofReal_integral_eq_lintegral_ofReal hi zn]
    refine lintegral_mono_ae ?_
    filter_upwards [h0,hz] with ω he hω
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) qp.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (by rwa [he] at hω) qp.le)
  refine (ENNReal.rpow_le_rpow a pos).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) pos,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity : 0 ≤ 1+w^γ),
    mul_one_div_cancel qp.ne',Real.rpow_one]

#print axioms clock
#print axioms expectation
#print axioms left_L1
#print axioms moment
end DS5.Peak
