import Unified.DotTakeover.SampleUpperClasses
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem postHitReal_integrable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} (J : ℕ)
    (H G : ℕ → Set Ω) (S : ℕ → Ω → ℝ) (hH : ∀ j, MeasurableSet (firstSlice H j))
    (hG : ∀ j, MeasurableSet (G j)) (hS : ∀ j, Integrable (S j) Q) :
    Integrable (postHitReal J H G S) Q := by
  apply integrable_finsetSum
  intro j hj
  apply integrable_finsetSum
  intro l hl
  by_cases h : j≤l
  · simp only [if_pos h]
    exact (hS l).indicator ((hH j).inter (hG l))
  · simpa [h] using (integrable_zero Ω ℝ Q)

theorem white_sample_upper_point (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {K : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = K μ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (solX : WhitePath W b.scheme γ μ X ux) (solY : WhitePath W b.scheme γ ν Y uy)
    {m0 : ℝ} (hm0 : 0 < m0)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (v0 Δ : ℝ≥0) (J : ℕ) (hJ : 0 < J) (hT : sampleTime v0 Δ J ≤ T)
    {a bstar M u C C1 e R0 ζ Cut : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ bstar) (hM : 0 < M)
    (hu : 0 < u) (hu' : u≤1) (hΔ : (Δ:ℝ)=(u^bstar)^(1/a))
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hR0 : 8≤R0) (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u) (hζ : 0 ≤ ζ) (hCut : 0≤Cut) (x : ℝ)
    (E : Set Ω) (hE : MeasurableSet[F v0] E)
    (G : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (G j))
    (hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar)
    (hShort : ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) (u^bstar) (Metric.ball x (R0*Real.sqrt u/4)) a C e)
    (hLarge : ∀ j<J, (Bias.law P (ratio X Y m0) T).real
      {w | u^bstar < obs (gapState X Y (sampleTime v0 Δ j) w) univ} ≤ ζ) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal
    let V := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/2)) w).toReal
    let I := fun j => E∩G j
    (∑ l ∈ Finset.range J, ∫ w in I l, S l w ∂Q) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*(Cut*Q.real E+
        ∫ w, firstWeightReal J (fun j => I j∩largeClass V Cut j) V w ∂Q)+
      2*(Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ)) := by
  intro Q S V I
  have hx := solX.data.adapted
  have hy := solY.data.adapted
  have hv := sampleTime_mono v0 Δ
  have hI : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (I j) := by
    intro j
    apply MeasurableSet.inter
    exact F.mono (show v0≤sampleTime v0 Δ j by unfold sampleTime; exact le_self_add) _ hE
    exact hG j
  have hI' : ∀ j, MeasurableSet (I j) := fun j => F.le _ _ (hI j)
  have mV : ∀ j, Measurable[F (sampleTime v0 Δ j)] (V j) :=
    fun j => (piMass_meas hx hy ho _ measurableSet_ball).ennreal_toReal
  have hs : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (smallClass V Cut j) :=
    fun j => measurableSet_le (mV j) measurable_const
  have hl : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (largeClass V Cut j) :=
    fun j => measurableSet_lt measurable_const (mV j)
  have hSm := firstSlice_meas hv (fun j => (hI j).inter (hs j))
  have hLg := firstSlice_meas hv (fun j => (hI j).inter (hl j))
  have hSm' : ∀ j, MeasurableSet (firstSlice (fun i => I i∩smallClass V Cut i) j) :=
    fun j => F.le _ _ (hSm j)
  have hLg' : ∀ j, MeasurableSet (firstSlice (fun i => I i∩largeClass V Cut i) j) :=
    fun j => F.le _ _ (hLg j)
  have iS : ∀ j, Integrable (S j) Q := fun j => pi_integrable hx hy ho (m0:=m0) (T:=T) _ measurableSet_ball
  have iV : ∀ j, Integrable (V j) Q := fun j => pi_integrable hx hy ho (m0:=m0) (T:=T) _ measurableSet_ball
  have hIwin : ∀ j<J, ∀ᵐ w ∂P, w∈I j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar := by
    intro j hj
    filter_upwards [hwin j hj] with w hw h
    exact hw h.2
  have hOsm := white_occupation_original b hγ huQ solX solY hm0 ho mart v0 Δ J hJ hT ha hb hM hu hu' hΔ hC hC1 he hR0 hD hζ x I (smallClass V Cut) hI hs hIwin hShort hLarge
  have hOlg := white_occupation_original b hγ huQ solX solY hm0 ho mart v0 Δ J hJ hT ha hb hM hu hu' hΔ hC hC1 he hR0 hD hζ x I (largeClass V Cut) hI hl hIwin hShort hLarge
  have hpoint := two_class_cover J I S V Cut (fun j w => ENNReal.toReal_nonneg)
  have hiS : Integrable (fun w => ∑ l ∈ Finset.range J, (I l).indicator (S l) w) Q :=
    integrable_finsetSum _ fun j _ => (iS j).indicator (hI' j)
  have hiSm := postHitReal_integrable J _ I S hSm' hI' iS
  have hiLg := postHitReal_integrable J _ I S hLg' hI' iS
  have hc := integral_mono hiS (hiSm.add hiLg) hpoint
  change (∫ w, ∑ l ∈ Finset.range J, (I l).indicator (S l) w ∂Q) ≤ (∫ w, postHitReal J (fun i => I i∩smallClass V Cut i) I S w+postHitReal J (fun i => I i∩largeClass V Cut i) I S w ∂Q) at hc
  rw [integral_finsetSum _ (fun j _ => (iS j).indicator (hI' j)),integral_add hiSm hiLg] at hc
  simp_rw [integral_indicator (hI' _)] at hc
  have hsw := small_first_weight_mean J E I V hCut (fun j _ => inter_subset_left) (F.le v0 _ hE) hSm' iV
  have hCoef : 0≤ (1+Real.exp (C1+1)*C)*(1+Real.log J) := by
    have hlog := Real.log_nonneg (show 1≤(J:ℝ) by exact_mod_cast hJ)
    positivity
  have hsw' := mul_le_mul_of_nonneg_left hsw hCoef
  nlinarith only [hc,hOsm,hOlg,hsw']

theorem marked_sample_upper_point (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {K : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = K μ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : Stable.MarkedPRM δ P F} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω} {μ ν : FM}
    (solX : MarkedPath W b.scheme γ μ X ux) (solY : MarkedPath W b.scheme γ ν Y uy)
    {m0 : ℝ} (hm0 : 0 < m0)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (v0 Δ : ℝ≥0) (J : ℕ) (hJ : 0 < J) (hT : sampleTime v0 Δ J ≤ T)
    {a bstar M u C C1 e R0 ζ Cut : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ bstar) (hM : 0 < M)
    (hu : 0 < u) (hu' : u≤1) (hΔ : (Δ:ℝ)=(u^bstar)^(1/a))
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (he : 0 ≤ e)
    (hR0 : 8≤R0) (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u) (hζ : 0 ≤ ζ) (hCut : 0≤Cut) (x : ℝ)
    (E : Set Ω) (hE : MeasurableSet[F v0] E)
    (G : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (G j))
    (hwin : ∀ j<J, ∀ᵐ w ∂P, w∈G j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar)
    (hShort : ∀ i : ℕ, 0 < i → i ≤ J → ShortLaplace K ((i:ℝ≥0)*Δ) (u^bstar) (Metric.ball x (R0*Real.sqrt u/4)) a C e)
    (hLarge : ∀ j<J, (Bias.law P (ratio X Y m0) T).real
      {w | u^bstar < obs (gapState X Y (sampleTime v0 Δ j) w) univ} ≤ ζ) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal
    let V := fun l w => (piMass X Y (sampleTime v0 Δ l) (Metric.ball x (R0*Real.sqrt u/2)) w).toReal
    let I := fun j => E∩G j
    (∑ l ∈ Finset.range J, ∫ w in I l, S l w ∂Q) ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*(Cut*Q.real E+
        ∫ w, firstWeightReal J (fun j => I j∩largeClass V Cut j) V w ∂Q)+
      2*(Real.exp (C1+1)*tailConstant ha hb hM*u^M+(J:ℝ)^2*(Real.exp (C1+1)*u^bstar*e*m0⁻¹+ζ)) := by
  intro Q S V I
  have hx := solX.data.adapted
  have hy := solY.data.adapted
  have hv := sampleTime_mono v0 Δ
  have hI : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (I j) := by
    intro j
    apply MeasurableSet.inter
    exact F.mono (show v0≤sampleTime v0 Δ j by unfold sampleTime; exact le_self_add) _ hE
    exact hG j
  have hI' : ∀ j, MeasurableSet (I j) := fun j => F.le _ _ (hI j)
  have mV : ∀ j, Measurable[F (sampleTime v0 Δ j)] (V j) :=
    fun j => (piMass_meas hx hy ho _ measurableSet_ball).ennreal_toReal
  have hs : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (smallClass V Cut j) :=
    fun j => measurableSet_le (mV j) measurable_const
  have hl : ∀ j, MeasurableSet[F (sampleTime v0 Δ j)] (largeClass V Cut j) :=
    fun j => measurableSet_lt measurable_const (mV j)
  have hSm := firstSlice_meas hv (fun j => (hI j).inter (hs j))
  have hLg := firstSlice_meas hv (fun j => (hI j).inter (hl j))
  have hSm' : ∀ j, MeasurableSet (firstSlice (fun i => I i∩smallClass V Cut i) j) :=
    fun j => F.le _ _ (hSm j)
  have hLg' : ∀ j, MeasurableSet (firstSlice (fun i => I i∩largeClass V Cut i) j) :=
    fun j => F.le _ _ (hLg j)
  have iS : ∀ j, Integrable (S j) Q := fun j => pi_integrable hx hy ho (m0:=m0) (T:=T) _ measurableSet_ball
  have iV : ∀ j, Integrable (V j) Q := fun j => pi_integrable hx hy ho (m0:=m0) (T:=T) _ measurableSet_ball
  have hIwin : ∀ j<J, ∀ᵐ w ∂P, w∈I j → obs (Y (sampleTime v0 Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar := by
    intro j hj
    filter_upwards [hwin j hj] with w hw h
    exact hw h.2
  have hOsm := marked_occupation_original δ b hγ huQ solX solY hm0 ho mart v0 Δ J hJ hT ha hb hM hu hu' hΔ hC hC1 he hR0 hD hζ x I (smallClass V Cut) hI hs hIwin hShort hLarge
  have hOlg := marked_occupation_original δ b hγ huQ solX solY hm0 ho mart v0 Δ J hJ hT ha hb hM hu hu' hΔ hC hC1 he hR0 hD hζ x I (largeClass V Cut) hI hl hIwin hShort hLarge
  have hpoint := two_class_cover J I S V Cut (fun j w => ENNReal.toReal_nonneg)
  have hiS : Integrable (fun w => ∑ l ∈ Finset.range J, (I l).indicator (S l) w) Q :=
    integrable_finsetSum _ fun j _ => (iS j).indicator (hI' j)
  have hiSm := postHitReal_integrable J _ I S hSm' hI' iS
  have hiLg := postHitReal_integrable J _ I S hLg' hI' iS
  have hc := integral_mono hiS (hiSm.add hiLg) hpoint
  change (∫ w, ∑ l ∈ Finset.range J, (I l).indicator (S l) w ∂Q) ≤ (∫ w, postHitReal J (fun i => I i∩smallClass V Cut i) I S w+postHitReal J (fun i => I i∩largeClass V Cut i) I S w ∂Q) at hc
  rw [integral_finsetSum _ (fun j _ => (iS j).indicator (hI' j)),integral_add hiSm hiLg] at hc
  simp_rw [integral_indicator (hI' _)] at hc
  have hsw := small_first_weight_mean J E I V hCut (fun j _ => inter_subset_left) (F.le v0 _ hE) hSm' iV
  have hCoef : 0≤ (1+Real.exp (C1+1)*C)*(1+Real.log J) := by
    have hlog := Real.log_nonneg (show 1≤(J:ℝ) by exact_mod_cast hJ)
    positivity
  have hsw' := mul_le_mul_of_nonneg_left hsw hCoef
  nlinarith only [hc,hOsm,hOlg,hsw']

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.white_sample_upper_point

#print axioms Unified.DotTakeover.SampleUpper.marked_sample_upper_point

