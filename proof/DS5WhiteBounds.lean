import DS5Observable

/-! The translated field is the same measurable rule read on the original
    array plus the exact Lebesgue overlap with the normalized rectangle. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified SheTheorem DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 2650000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {Ξ : Type*} [MeasurableSpace Ξ] {z : Ω → Ξ} {ξ γ q R d H K L : ℝ}
  {U : Paths.Field (Ξ × ArrayW)}

def readOn (U : Paths.Field (Ξ × ArrayW)) (D : Ω → Ξ × ArrayW) : Paths.Field Ω :=
  fun t ω y => U t (D ω) y

theorem observable_amp (ξ γ : ℝ) (hm : Measurable (fld U)) : Measurable (b ξ γ U) := by
  unfold b amp
  fun_prop

theorem observable_total (ξ γ : ℝ) (hm : Measurable (fld U)) :
    Measurable (total ξ γ U) := by
  rw [funext (scale ξ γ U)]
  exact measurable_const.mul (measurable_const.mul
    (observable_amp ξ γ hm).stronglyMeasurable.integral_prod_right'.measurable)

theorem integrable_event (ξ γ : ℝ) (hm : Measurable (fld U)) :
    MeasurableSet {x | Integrable (fun p => b ξ γ U (x,p)) area} := by
  have h := observable_amp ξ γ hm
  have e : {x | Integrable (fun p => b ξ γ U (x,p)) area} =
      {x | (∫⁻ p, ‖b ξ γ U (x,p)‖ₑ ∂area) < ∞} := by
    ext x
    have m : Measurable (fun p => b ξ γ U (x,p)) :=
      h.comp (measurable_const.prodMk measurable_id)
    simp only [mem_setOf_eq,Integrable,m.aestronglyMeasurable,true_and,
      hasFiniteIntegral_iff_eNorm]
  rw [e]
  exact measurableSet_lt (h.enorm.lintegral_prod_right') measurable_const

variable (W : WhiteNoise P F)
theorem upper_white (hz0 : Measurable[F 0] z) (hm : Measurable (fld U))
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hu : Paths.PredictableField F.predictable (readOn U (original W z)))
    (hb : FieldBounds P F (readOn U (original W z)) q d H) :
    let S := total ξ γ U ∘ changed W z
    Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
    ∀ᵐ ω ∂P, P[(fun x => (S x)^q) | F 0] ω ≤ upper γ H := by
  let u := readOn U (original W z)
  let X := coordinate W
  let Q := mean (fun p => (fld u p)^q)
  let S := total ξ γ u
  let r := (1-γ)⁻¹
  let V := fun ω => (S ω)^q
  let Z := fun ω => (tilt X ω)^r
  let Y := fun ω => tilt X ω * V ω
  have ms : Measurable S := total_meas ξ γ hu
  have mv : Measurable V := ms.pow_const q
  have ip : Integrable Q P := mean_int hb.power_int
  obtain ⟨iz,hz⟩ := tilt_moment_of_standard (F.le 0) (coordinate_meas W)
    (coordinate_law W) (coordinate_indep W) r
  have ib : Integrable (γ • Q + (1-γ) • Z) P := (ip.smul _).add (iz.smul _)
  have bnd : Y ≤ᵐ[P] γ • Q + (1-γ) • Z :=
    weighted hξ hg hg' hq hu hb.first_int hb.power_int X
  have nn (ω : Ω) : 0 ≤ S ω := total_nn hξ hg.le hg'.le u ω
  have iy : Integrable Y P := by
    apply ib.mono' ((tilt_meas (coordinate_meas W)).mul mv).aestronglyMeasurable
    filter_upwards [bnd] with ω h
    have hp : 0 ≤ Y ω := mul_nonneg (exp_pos _).le (rpow_nonneg (nn ω) _)
    change ‖Y ω‖ ≤ _
    rwa [Real.norm_eq_abs,abs_of_nonneg hp]
  let B := total ξ γ U
  let T := changed W z
  have mb : Measurable B := observable_total ξ γ hm
  obtain ⟨iv,heq⟩ := pull_array W hz0 (H:=fun p => B p ^ q) (mb.pow_const q) iy
  have is : Integrable (B ∘ T) P := by
    apply ((integrable_const (1:ℝ)).add iv).mono' (mb.comp (changed_meas W hz0)).aestronglyMeasurable
    filter_upwards with ω
    change ‖B (T ω)‖ ≤ 1 + (B (T ω))^q
    rw [Real.norm_eq_abs,abs_of_nonneg (total_nn hξ hg.le hg'.le U (T ω))]
    rcases le_total (B (T ω)) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (rpow_nonneg (total_nn hξ hg.le hg'.le U (T ω)) _))
    · have hpow := Real.rpow_le_rpow_of_exponent_le h hq.le
      rw [Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨is,iv,?_⟩
  filter_upwards [heq,condExp_mono (m:=F 0) iy ib bnd,
    condExp_add (ip.smul γ) (iz.smul (1-γ)) (F 0),condExp_smul (μ:=P) γ Q (F 0),
    condExp_smul (μ:=P) (1-γ) Z (F 0),hz,hb.power] with ω eq h ha hx ht he hp
  change P[(fun x => B (T x)^q) | F 0] ω ≤ _
  refine eq.trans_le (h.trans ?_)
  change P[Z | F 0] ω = normalMoment r at he
  change P[γ • Q + (1-γ) • Z | F 0] ω = _ at ha
  rw [ha,Pi.add_apply,hx,ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he]
  exact add_le_add (mul_le_mul_of_nonneg_left hp hg.le) le_rfl

theorem lower_white (hz0 : Measurable[F 0] z) (hm : Measurable (fld U))
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hd : 0 < d) (hr : 0 < R) (hsmall : ξ^γ ≤ d^γ/2) (htail : tailFactor q R * H ≤ d)
    (hu : Paths.PredictableField F.predictable (readOn U (original W z)))
    (hb : FieldBounds P F (readOn U (original W z)) q d H)
    (order : ∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld U (original W z ω,p) ≤ fld U (changed W z ω,p))
    (i : Integrable (total ξ γ U ∘ changed W z) P) :
    ∀ᵐ ω ∂P, d / multiplier γ d R ≤ P[total ξ γ U ∘ changed W z | F 0] ω := by
  let S := total ξ γ U ∘ changed W z
  let u := readOn U (original W z)
  let Q := mean (fun x => fld u x^q)
  let k := multiplier γ d R
  let c := tailFactor q R
  have hk : 0 < k := by unfold k multiplier; positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (rpow_nonneg hr.le _)
  have ib := b_int hξ hg.le hg'.le hu hb.first_int
  have hp : ∀ᵐ ω ∂P, Integrable (fun p => b ξ γ U (changed W z ω,p)) area :=
    transfer_ae W hz0 (p:=fun x => Integrable (fun p => b ξ γ U (x,p)) area)
      (integrable_event ξ γ hm) ib.prod_right_ae
  have l : mean (fld u) ≤ᵐ[P] (fun _ => d) + c • Q + k • S := by
    filter_upwards [order,hb.first_int.prod_right_ae,hb.power_int.prod_right_ae,
      hp] with ω h hu' hj hb'
    exact lower_path hξ hg hg' hq hd hr hsmall U (original W z ω) (changed W z ω) h hu' hj hb'
  have ia := mean_int hb.first_int
  have iq : Integrable Q P := mean_int hb.power_int
  have id : Integrable (fun _ => d) P := integrable_const _
  have h := condExp_mono (m:=F 0) ia ((id.add (iq.smul c)).add (i.smul k)) l
  filter_upwards [hb.first,hb.power,h,condExp_add (id.add (iq.smul c)) (i.smul k) (F 0),
    condExp_add id (iq.smul c) (F 0),condExp_smul (μ:=P) c Q (F 0),
    condExp_smul (μ:=P) k S (F 0)] with ω hlo hup ha h1 h2 h3 h4
  rw [h1,Pi.add_apply,h2,Pi.add_apply,condExp_const (F.le 0),h3,h4,
    Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul] at ha
  have ht : c * P[Q | F 0] ω ≤ d := (mul_le_mul_of_nonneg_left hup hc).trans htail
  change d / k ≤ P[S | F 0] ω
  apply (div_le_iff₀' hk).mpr
  linarith only [hlo,ht,ha,hd]


#print axioms upper_white
#print axioms lower_white
end DS5.Gauss
