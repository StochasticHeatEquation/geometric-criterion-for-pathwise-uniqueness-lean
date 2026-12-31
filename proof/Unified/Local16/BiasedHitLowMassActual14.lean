import Unified.Local16.BiasedRestartActual14
import Unified.DotTakeover.WindowBackward05
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong Unified.Local16.Window05
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {γ : ℝ}
    {n : ℕ} {v : Fin n → ℝ≥0} {H : Fin n → Set Ω} {T : ℝ≥0}
    {B : Set ℝ} {ζ d C err τ massExp : ℝ}

/-- Exactly the still-upstream original short-Laplace estimate with its
ordinary marginal Laplace factor and uniform additive error at each grid
duration. Increments are represented by the ordered upper start. -/
def ShortLaplaceGrid {E : Type} [MeasurableSpace E] (sol : Family E)
    (v : Fin n → ℝ≥0) (T : ℝ≥0) (B : Set ℝ) (ζ C err massExp : ℝ) : Prop :=
  ∀ (ρ : Measure E) (_ : IsProbabilityMeasure ρ) (K : Laws E) (_ : IsMarkovKernel K)
    (f : Reader E),
    RepresentsFamily sol ρ K f →
    ∀ (i : Fin n) (l u : State), l.toMeasure ≤ u.toMeasure →
      readerDelta ρ f B ζ (T-v i) l u ≤
        readerF ρ f B ζ (T-v i) l *
          (C * (((T-v i : ℝ≥0):ℝ)^(-massExp)) * ((u.mass:ℝ)-(l.mass:ℝ)) + err)

theorem readerF_unit {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Reader E} (hf : Measurable f) (hB : MeasurableSet B) (hζ : 0 < ζ)
    (h : ℝ≥0) (l : State) : 0 ≤ readerF ρ f B ζ h l ∧ readerF ρ f B ζ h l ≤ 1 := by
  have hi := readerLaplace_integrable (ρ':=ρ) hf hB hζ h l
  unfold readerF
  refine ⟨integral_nonneg fun z => (stateLaplace_bounds B hζ _).1,?_⟩
  exact (integral_mono hi (integrable_const 1) (fun z => (stateLaplace_bounds B hζ _).2)).trans_eq
    (by simp)

theorem massPower_pos {a γ : ℝ} (h : RootAux.Admissible a γ) : 0 < massPower a γ := by
  change 0 < (3-a)/(2*(a-a*γ))+1/2
  have hα : 0 < a := zero_lt_one.trans h.lower
  have hnum : 0 < 3-a := by linarith [h.upper]
  have hden : 0 < a-a*γ := by
    rw [show a-a*γ = a*(1-γ) by ring]
    exact mul_pos hα (sub_pos.mpr h.sub)
  positivity

theorem low_from_actual_restart {E : Type} [MeasurableSpace E] {sol : Family E}
    {ρ : Measure E} [IsProbabilityMeasure ρ] {K : Laws E} [IsMarkovKernel K] {f : Reader E}
    (hf : RepresentsFamily sol ρ K f)
    (hrest : ∀ s h A, MeasurableSet[F s] A → ∀ B, MeasurableSet B → ∀ ζ, 0 < ζ →
      (∫⁻ ω in A, lapDiff X Y (s+h) B ζ ω ∂P) =
        ∫⁻ ω in A, ENNReal.ofReal (readerDelta ρ f B ζ h (Y s ω) (X s ω)) ∂P)
    (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hm : Martingale (ratio X Y d) F P) (hd : 0 < d) (hζ : 0 < ζ)
    (hB : MeasurableSet B) (hτ : 0 < τ) (ha : 0 < massExp)
    (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (hT : T ≤ 2) (hShort : ShortLaplaceGrid sol v T B ζ C err massExp) :
    let Q := Bias.law P (ratio X Y d) 2
    (∫⁻ ω in hit H ∩ low X T B ζ, normalized X Y T (testOne B) ω ∂Q) ≤
      ENNReal.ofReal (Real.exp 1*ζ*C*τ^(-massExp))*Q (hit H) +
      ENNReal.ofReal (Real.exp 1*ζ*(err/d)) := by
  have hCp : 0 ≤ C*τ^(-massExp) := mul_nonneg hC (Real.rpow_nonneg hτ.le _)
  have hExp : 0 ≤ Real.exp 1*ζ := mul_nonneg (Real.exp_nonneg _) hζ.le
  have hLap (i : Fin n) :
      (∫⁻ ω in first H i, lapDiff X Y T B ζ ω ∂P) ≤
      ENNReal.ofReal (C*τ^(-massExp)) *
        (∫⁻ ω in first H i, ENNReal.ofReal (massDifference X Y ω (v i)) ∂P) +
        ENNReal.ofReal err * P (first H i) := by
    have he := hrest (v i) (T-v i) (first H i) (first_meas hv hH i) B hB ζ hζ
    rw [add_tsub_cancel_of_le (hvt i)] at he
    rw [he]
    have hp : ((T-v i : ℝ≥0):ℝ)^(-massExp) ≤ τ^(-massExp) :=
      Real.rpow_le_rpow_of_nonpos hτ (hδ i).1 (neg_nonpos.mpr ha.le)
    have hε : 0 ≤ ((T-v i : ℝ≥0):ℝ)^(-massExp) := Real.rpow_nonneg (by positivity) _
    have hpoint : ∀ᵐ ω ∂P.restrict (first H i),
        ENNReal.ofReal (readerDelta ρ f B ζ (T-v i) (Y (v i) ω) (X (v i) ω)) ≤
          ENNReal.ofReal (C*τ^(-massExp)) * ENNReal.ofReal (massDifference X Y ω (v i)) +
          ENNReal.ofReal err := by
      filter_upwards [ae_restrict_of_ae ho] with ω hw
      have hord := hw (v i)
      have hm0 : 0 ≤ massDifference X Y ω (v i) := by
        apply sub_nonneg.mpr
        apply NNReal.coe_le_coe.mpr
        rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
        exact hord univ
      have hF := readerF_unit (ρ:=ρ) hf.measurable hB hζ (T-v i) (Y (v i) ω)
      have hlap := hShort ρ inferInstance K inferInstance f hf i (Y (v i) ω) (X (v i) ω) hord
      change readerDelta ρ f B ζ (T-v i) (Y (v i) ω) (X (v i) ω) ≤
        readerF ρ f B ζ (T-v i) (Y (v i) ω) *
          (C * (((T-v i : ℝ≥0):ℝ)^(-massExp)) * massDifference X Y ω (v i) + err) at hlap
      have hmul : 0 ≤ C * (((T-v i : ℝ≥0):ℝ)^(-massExp)) * massDifference X Y ω (v i) + err :=
        add_nonneg (mul_nonneg (mul_nonneg hC hε) hm0) herr
      have hh := hlap.trans ((mul_le_of_le_one_left hmul hF.2).trans
        (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hm0) _))
      rw [← ENNReal.ofReal_mul hCp,← ENNReal.ofReal_add (mul_nonneg hCp hm0) herr]
      exact ENNReal.ofReal_le_ofReal hh
    refine (lintegral_mono_ae hpoint).trans_eq ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hmain := low_grid hx hy ho hd hζ hm hB hv hH hvt hT hLap
  rw [← ENNReal.ofReal_mul hExp,← mul_assoc] at hmain
  change _ ≤ _ + _ at hmain ⊢
  have he : ENNReal.ofReal (Real.exp 1*ζ*(err/d)) =
      ENNReal.ofReal (Real.exp 1*ζ)*(ENNReal.ofReal d)⁻¹*ENNReal.ofReal err := by
    rw [ENNReal.ofReal_mul hExp,ENNReal.ofReal_div_of_pos hd,div_eq_mul_inv]
    ac_rfl
  rw [he]
  exact hmain

theorem biased_hit_low_mass_white (W : WhiteNoise P F) {b : Regular 2}
    (hg : RootAux.Admissible 2 γ) (hX : WhitePath W b.val γ μ X u)
    (hY : WhitePath W b.val γ ν Y w) (hord : ν.toMeasure ≤ μ.toMeasure)
    (hd : 0 < d) (hζ : 0 < ζ) (hB : MeasurableSet B) (hτ : 0 < τ)
    (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (hT : T ≤ 2)
    (hShort : ShortLaplaceGrid (WhiteLaw.{0} b γ) v T B ζ C err (massPower 2 γ)) :
    let Q := Bias.law P (ratio X Y d) 2
    (∫⁻ ω in hit H ∩ low X T B ζ, normalized X Y T (testOne B) ω ∂Q) ≤
      ENNReal.ofReal (Real.exp 1*ζ*C*τ^(-massPower 2 γ))*Q (hit H) +
      ENNReal.ofReal (Real.exp 1*ζ*(err/d)) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,ho,hr⟩ := white_actual_restart W hg hX hY hord
  exact low_from_actual_restart hf hr hX.data.adapted hY.data.adapted ho
    (sampling_ratio_martingale (L:=.white W) (c:=b.val) hX hY d) hd hζ hB hτ (massPower_pos hg)
    hC herr hv hH hvt hδ hT hShort

theorem biased_hit_low_mass_marked {a : Index} (L : MarkedPRM a P F) {b : Regular a.val}
    (hg : RootAux.Admissible a.val γ) (hX : MarkedPath L b.val γ μ X u)
    (hY : MarkedPath L b.val γ ν Y w) (hord : ν.toMeasure ≤ μ.toMeasure)
    (hd : 0 < d) (hζ : 0 < ζ) (hB : MeasurableSet B) (hτ : 0 < τ)
    (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (hT : T ≤ 2)
    (hShort : ShortLaplaceGrid (MarkedLaw.{0} (α:=a) b γ) v T B ζ C err (massPower a.val γ)) :
    let Q := Bias.law P (ratio X Y d) 2
    (∫⁻ ω in hit H ∩ low X T B ζ, normalized X Y T (testOne B) ω ∂Q) ≤
      ENNReal.ofReal (Real.exp 1*ζ*C*τ^(-massPower a.val γ))*Q (hit H) +
      ENNReal.ofReal (Real.exp 1*ζ*(err/d)) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,ho,hr⟩ := marked_actual_restart L hg hX hY hord
  exact low_from_actual_restart hf hr hX.data.adapted hY.data.adapted ho
    (sampling_ratio_martingale (L:=.marked L) (c:=b.val) hX hY d) hd hζ hB hτ (massPower_pos hg)
    hC herr hv hH hvt hδ hT hShort

theorem low_error_vanish {d err : ℕ → ℝ} (h : Tendsto (fun n => err n / d n) atTop (𝓝 0))
    (ζ : ℝ) : Tendsto (fun n => Real.exp 1*ζ*(err n/d n)) atTop (𝓝 0) := by
  simpa only [mul_zero] using h.const_mul (Real.exp 1*ζ)

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.biased_hit_low_mass_white
#print axioms SHEG14.FirstHit.biased_hit_low_mass_marked
#print axioms SHEG14.FirstHit.low_error_vanish
