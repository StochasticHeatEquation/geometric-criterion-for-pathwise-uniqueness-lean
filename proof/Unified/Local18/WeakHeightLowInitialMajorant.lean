import ComparisonInputs

/-! Exact proof reuse of the independently validated General Clock helper, in the
cap component namespace so capped-height does not depend on off-box acceptance.
For a general bounded residual on the same physical slab, the low-event
bound is integrated by testing against each initial-past event. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
attribute [local instance] slabTimeProb

def initialMajorantIntensity {Ω : Type*} (α : ℝ) (R : Ω → ℝ × ℝ → ℝ) (w : Ω) (z : ℝ × ℝ) :=
  heatKernel (4-2*z.1) z.2 ^ α * |R w z|^α

def initialMajorantEnvelope (α B : ℝ) : ℝ :=
  2 * (2*heatKernel 4 0)^(α-1) * B^α

theorem initialMajorantEnvelope_nonneg {α B : ℝ} (hB : 0 ≤ B) :
    0 ≤ initialMajorantEnvelope α B := by
  have h := heatKernel_nonneg 4 0
  unfold initialMajorantEnvelope
  positivity

theorem initial_majorant_intensity_le {α B R r y : ℝ} (ha : 1 < α) (hB : 0 ≤ B)
    (hr : r ∈ Icc (0:ℝ) 1) (hR : |R| ≤ B) :
    heatKernel (4-2*r) y ^ α * |R|^α ≤ initialMajorantEnvelope α B * heatKernel 4 y := by
  have ht : 0 < 4-2*r := by linarith [hr.2]
  have p : 0 < heatKernel (4-2*r) y := heatKernel_pos ht y
  have bnd : heatKernel (4-2*r) y ≤ 2*heatKernel 4 y := by
    refine (kernelCompare ht (by linarith [hr.1] : 4-2*r ≤ 4) y).trans
      (mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg _ _))
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ht)]
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact ⟨by positivity,by linarith [hr.2]⟩
  have bnd' : heatKernel (4-2*r) y ≤ 2*heatKernel 4 0 :=
    bnd.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (by norm_num) y) (by norm_num))
  have q := Real.rpow_le_rpow p.le bnd' (sub_nonneg.mpr ha.le)
  have e := mul_le_mul bnd q (Real.rpow_nonneg p.le _) (mul_nonneg (by norm_num) (heatKernel_nonneg 4 y))
  have ex : heatKernel (4-2*r) y * heatKernel (4-2*r) y ^ (α-1) =
      heatKernel (4-2*r) y ^ α := by
    nth_rw 1 [← Real.rpow_one (heatKernel (4-2*r) y)]
    rw [← Real.rpow_add p,show (1:ℝ)+(α-1)=α by ring]
  rw [ex] at e
  have b := Real.rpow_le_rpow (abs_nonneg R) hR (show 0 ≤ α by linarith)
  refine (mul_le_mul e b (Real.rpow_nonneg (abs_nonneg R) _) (mul_nonneg (mul_nonneg (by norm_num) (heatKernel_nonneg 4 y))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (heatKernel_nonneg 4 0)) _))).trans_eq ?_
  unfold initialMajorantEnvelope
  ring

def initialClockDecayConstant (α B A : ℝ) : ℝ :=
  (∫ z, initialMajorantEnvelope α B*A*401^(10*α)*tiltedKernel α z ∂slab)+1

theorem initialClockDecayConstant_pos {α B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 < initialClockDecayConstant α B A := by
  have pK := initialMajorantEnvelope_nonneg (α := α) hB
  have pM : 0 ≤ ∫ z, initialMajorantEnvelope α B*A*401^(10*α)*tiltedKernel α z ∂slab :=
    integral_nonneg fun z =>
      mul_nonneg (by positivity) (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)
  unfold initialClockDecayConstant
  linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {t : ℝ≥0} {α B H : ℝ}

theorem initial_general_clock_decay {A : ℝ} (hA : 0 < A) (ha : 1 < α) (ha' : α ≤ 2)
    (hB : 0 ≤ B) :
    ∀ (N : Ω → FiniteMeasure ℝ) (I R : Ω → ℝ × ℝ → ℝ),
      Measurable[F t] N → Measurable (Function.uncurry I) → Measurable (Function.uncurry R) →
      (∀ᵐ p ∂P.prod slab, |R p.1 p.2| ≤ B ∧ (H < I p.1 p.2 → R p.1 p.2 = 0)) →
      (∀ᵐ z ∂slab, ∀ᵐ w ∂P,
        P[{w | I w z ≤ H}.indicator (fun _ => (1:ℝ)) | F t] w ≤
          A * (1+∫ y, heatKernel (400+z.1) (z.2-y) ∂(N w : Measure ℝ))^(-10*α)) →
      ∀ᵐ w ∂P, P[slabIntegral (initialMajorantIntensity α R) | F t] w ≤
        initialClockDecayConstant α B A*(1+heatMoment (N w) 1)^(-10*α) := by
  have : SFinite slab := by unfold slab; infer_instance
  let K := initialMajorantEnvelope α B
  have pK : 0 ≤ K := initialMajorantEnvelope_nonneg hB
  let M (z : ℝ × ℝ) := K*A*401^(10*α)*tiltedKernel α z
  have iM : Integrable M slab := (tiltedIntegrable ha').const_mul _
  have pM : 0 ≤ ∫ z, M z ∂slab := integral_nonneg fun z =>
    mul_nonneg (by positivity) (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)
  intro N I R mN mI mR cap low
  let G := initialMajorantIntensity α R
  let D := fun w => (1+heatMoment (N w) 1)^(-10*α)
  have rz : ∀ᵐ z ∂slab, z.1 ∈ Icc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae
      (show ∀ᵐ r ∂slabTime, r ∈ Icc (0:ℝ) 1 from ae_restrict_mem measurableSet_Icc)
  have mk : Measurable (fun p : Ω × ℝ × ℝ => heatKernel (4-2*p.2.1) p.2.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    · fun_prop
    · exact measurable_const
  have mG : Measurable (Function.uncurry G) :=
    (mk.pow_const α).mul ((continuous_abs.measurable.comp mR).pow_const α)
  have iG : Integrable (Function.uncurry G) (P.prod slab) := by
    refine ((measurePreserving_snd (μ := P)).integrable_comp_of_integrable
      (envelopeIntegrable K)).mono' mG.aestronglyMeasurable ?_
    filter_upwards [cap,(Measure.quasiMeasurePreserving_snd (μ := P)).ae rz] with p hp hr
    change ‖G p.1 p.2‖ ≤ envelope K p.2
    rw [Real.norm_of_nonneg (show 0 ≤ G p.1 p.2 from
      mul_nonneg (Real.rpow_nonneg (heatKernel_nonneg _ _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
    exact initial_majorant_intensity_le ha hB hr hp.1
  obtain ⟨md,id,pd⟩ := decayWeight (P := P) ha mN
  have bound : ∀ᵐ w ∂P, P[slabIntegral G | F t] w ≤ (∫ z, M z ∂slab)*D w := by
    apply clockMajorant md id iM iG
    have ca := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae cap)
    filter_upwards [ca,low,iG.prod_left_ae,rz] with z cz lz iz hr
    intro E hE
    let J := {w | I w z ≤ H}.indicator (fun _ => (1:ℝ))
    have mi : Measurable (fun w => I w z) := mI.comp (measurable_id.prodMk measurable_const)
    have ij : Integrable J P := (integrable_const _).indicator (measurableSet_le mi measurable_const)
    have p : 0 ≤ K*heatKernel 4 z.2 := mul_nonneg pK (heatKernel_nonneg _ _)
    have test : (∫ w in E, G w z ∂P) ≤ K*heatKernel 4 z.2 * ∫ w in E, J w ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae iz.integrableOn (ij.const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_of_ae cz] with w hw
      change |R w z| ≤ B ∧ (H < I w z → R w z = 0) at hw
      by_cases e : I w z ≤ H
      · rw [show J w = 1 from indicator_of_mem e _,mul_one]
        exact initial_majorant_intensity_le ha hB hr hw.1
      · rw [show J w = 0 from indicator_of_notMem e _,mul_zero]
        unfold G initialMajorantIntensity
        rw [hw.2 (lt_of_not_ge e),abs_zero,Real.zero_rpow (by linarith : α ≠ 0),mul_zero]
    refine test.trans ?_
    rw [← setIntegral_condExp (F.le t) ij hE,← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae (integrable_condExp.const_mul _).integrableOn (id.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae lz] with w hw
    have b := hw.trans (mul_le_mul_of_nonneg_left (descentTransfer (N w) ha hr z.2) hA.le)
    refine (mul_le_mul_of_nonneg_left b p).trans_eq ?_
    unfold M tiltedKernel
    ring
  exact bound.mono fun w e => e.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (pd w))

end Unified.Local18
#print axioms Unified.Local18.initial_general_clock_decay
