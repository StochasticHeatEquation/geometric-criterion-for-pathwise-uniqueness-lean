import DS5GaussAvg
import DS5Poles

/-! Conditional bounds for the Gaussian source evaluated on the translated
    input. All terms on the right of the q-bound use the original law. -/
noncomputable section
open MeasureTheory Set Filter Real Unified DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 2300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {ξ γ q R d H K L : ℝ}
  {X : Ω → ℝ} {T : Ω → Ω}

def upper (γ H : ℝ) := γ * H + (1-γ)*normalMoment ((1-γ)⁻¹)

theorem upper_cond (hs : Shift P (F 0) X T)
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hu : Paths.PredictableField F.predictable u) (hb : FieldBounds P F u q d H) :
    let S := (total ξ γ u) ∘ T
    Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
    ∀ᵐ ω ∂P, P[(fun x => (S x)^q) | F 0] ω ≤ upper γ H := by
  let Q := mean (fun p => (fld u p)^q)
  let S := total ξ γ u
  let r := (1-γ)⁻¹
  let V := fun ω => (S ω)^q
  let Z := fun ω => (tilt X ω)^r
  let Y := fun ω => tilt X ω * V ω
  have ms : Measurable S := total_meas ξ γ hu
  have mv : Measurable V := ms.pow_const q
  have ip : Integrable Q P := mean_int hb.power_int
  obtain ⟨iz,hz⟩ := tilt_moment (F.le 0) hs r
  have ib : Integrable (γ • Q + (1-γ) • Z) P := (ip.smul _).add (iz.smul _)
  have bnd : Y ≤ᵐ[P] γ • Q + (1-γ) • Z :=
    weighted hξ hg hg' hq hu hb.first_int hb.power_int X
  have nn (ω : Ω) : 0 ≤ S ω := total_nn hξ hg.le hg'.le u ω
  have iy : Integrable Y P := by
    apply ib.mono' ((tilt_meas hs.coordinate).mul mv).aestronglyMeasurable
    filter_upwards [bnd] with ω h
    have hp : 0 ≤ Y ω := mul_nonneg (exp_pos _).le (rpow_nonneg (nn ω) _)
    change ‖Y ω‖ ≤ _
    rwa [Real.norm_eq_abs,abs_of_nonneg hp]
  obtain ⟨iv,heq⟩ := pull (F.le 0) hs mv iy
  have is : Integrable (S ∘ T) P := by
    apply ((integrable_const (1:ℝ)).add iv).mono' (ms.comp hs.map).aestronglyMeasurable
    filter_upwards with ω
    change ‖S (T ω)‖ ≤ 1 + (S (T ω))^q
    rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    rcases le_total (S (T ω)) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (rpow_nonneg (nn _) _))
    · have hpow := Real.rpow_le_rpow_of_exponent_le h hq.le
      rw [Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨is,iv,?_⟩
  filter_upwards [heq,condExp_mono (m:=F 0) iy ib bnd,
    condExp_add (ip.smul γ) (iz.smul (1-γ)) (F 0),condExp_smul (μ:=P) γ Q (F 0),
    condExp_smul (μ:=P) (1-γ) Z (F 0),hz,hb.power] with ω eq h ha hx ht he hp
  change P[V ∘ T | F 0] ω ≤ _
  refine eq.trans_le (h.trans ?_)
  change P[Z | F 0] ω = normalMoment r at he
  change P[γ • Q + (1-γ) • Z | F 0] ω = _ at ha
  rw [ha,Pi.add_apply,hx,ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he]
  exact add_le_add (mul_le_mul_of_nonneg_left hp hg.le) le_rfl

theorem lower_cond (hs : Shift P (F 0) X T)
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hd : 0 < d) (hr : 0 < R) (hsmall : ξ^γ ≤ d^γ/2) (htail : tailFactor q R * H ≤ d)
    (hu : Paths.PredictableField F.predictable u) (hb : FieldBounds P F u q d H)
    (order : ∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld u (T ω,p))
    (i : Integrable (total ξ γ u ∘ T) P) :
    ∀ᵐ ω ∂P, d / multiplier γ d R ≤ P[total ξ γ u ∘ T | F 0] ω := by
  let S := total ξ γ u ∘ T
  let Q := mean (fun x => fld u x^q)
  let k := multiplier γ d R
  let c := tailFactor q R
  have hk : 0 < k := by unfold k multiplier; positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (rpow_nonneg hr.le _)
  have ib := b_int hξ hg.le hg'.le hu hb.first_int
  have l : mean (fld u) ≤ᵐ[P] (fun _ => d) + c • Q + k • S := by
    filter_upwards [order,hb.first_int.prod_right_ae,hb.power_int.prod_right_ae,
      (quasi hs).ae ib.prod_right_ae] with ω h hu' hj hb'
    exact lower_path hξ hg hg' hq hd hr hsmall u ω (T ω) h hu' hj hb'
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

theorem gaussian_from_poles (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (_hq : q < 2) (hk : 0 ≤ K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (X : Ω → ℝ) (T : Ω → Ω) (g : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω) (ξ : ℝ),
        Shift P (F 0) X T → 0 < ξ → ξ ≤ ξ₀ → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Paths.PredictableField F.predictable u → PoleReads P F g u γ q K →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld u (T ω,p)) →
        let S := total ξ γ u ∘ T
        Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
        ∀ᵐ ω ∂P, c ≤ P[S | F 0] ω ∧ P[(fun x => (S x)^q) | F 0] ω ≤ C := by
  have hγ : 0 < γ := by linarith
  have hq : 1 < q := by linarith
  obtain ⟨d,H,hd,hh,field⟩ := uniform_fields (P:=P) (F:=F) hL hγ (zero_lt_one.trans hq) hk
  obtain ⟨R,hr,hR⟩ := choose_tail hq hd hh
  obtain ⟨ξ₀,hpos,hξ⟩ := choose_xi hγ hd
  refine ⟨ξ₀,d / multiplier γ d R,upper γ H,hpos,by unfold multiplier; positivity,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le hh) (mul_pos (sub_pos.mpr hg') (exp_pos _)),?_⟩
  intro X T g u ξ hs hp hl hb hu ht ho
  have f := field g u hb hu ht
  obtain ⟨i,j,h⟩ := upper_cond hs hp.le hγ hg' hq hu f
  exact ⟨i,j,(lower_cond hs hp.le hγ hg' hq hd hr (hξ _ hp hl) hR hu f ho i).and h⟩

#print axioms upper_cond
#print axioms lower_cond
#print axioms gaussian_from_poles
end DS5.Gauss
