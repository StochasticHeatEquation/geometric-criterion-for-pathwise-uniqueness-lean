import DS5Tilt
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The normalized white-noise source has density √2/√|B| times the
    regularized amplitude. On the translated input the whole field is read
    at the translated configuration. -/
noncomputable section
open MeasureTheory Set Filter Real Unified DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 1900000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {ξ γ q R d : ℝ}

def b (ξ γ : ℝ) (u : Paths.Field Ω) (p : Ω × XY) := amp ξ γ (fld u p)
def total (ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :=
  ∫ p, (sqrt 2 / sqrt (area.real univ)) * b ξ γ u (ω,p) ∂area

theorem scale (ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    total ξ γ u ω = (1/2:ℝ) * mean (b ξ γ u) ω := by
  have h : sqrt 2 / sqrt ((1:ℝ)/8) = 4 := by
    rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (2:ℝ)/((1:ℝ)/8) = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  rw [total,integral_const_mul,area_mass,h,mean]
  ring

theorem bmeas (ξ γ : ℝ) (hu : Paths.PredictableField F.predictable u) :
    Measurable (b ξ γ u) := by
  have h := field_meas hu
  unfold b amp
  fun_prop

theorem total_meas (ξ γ : ℝ) (hu : Paths.PredictableField F.predictable u) :
    Measurable (total ξ γ u) := by
  rw [funext (scale ξ γ u)]
  exact measurable_const.mul (measurable_const.mul
    (bmeas ξ γ hu).stronglyMeasurable.integral_prod_right'.measurable)

theorem bpow_int (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hq : 0 < q)
    (hu : Paths.PredictableField F.predictable u)
    (hi : Integrable (fun p => fld u p ^ q) (P.prod area)) :
    Integrable (fun p => b ξ γ u p ^ q) (P.prod area) := by
  apply ((integrable_const (1:ℝ)).add hi).mono' ((bmeas ξ γ hu).pow_const q).aestronglyMeasurable
  filter_upwards with p
  have hn : 0 ≤ fld u p := (u p.2.1 p.1 p.2.2).coe_nonneg
  unfold b
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (amp_bounds hξ hg hg' hn).1 _)]
  exact amp_power hn hξ hg hg' hq

theorem b_int (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u) (hi : Integrable (fld u) (P.prod area)) :
    Integrable (b ξ γ u) (P.prod area) := by
  simpa only [Real.rpow_one] using bpow_int hξ hg hg' (q:=1) zero_lt_one hu (P:=P)
    (by simpa only [Real.rpow_one] using hi)

theorem total_nn (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (u : Paths.Field Ω) (ω : Ω) :
    0 ≤ total ξ γ u ω := by
  rw [scale,mean]
  exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (integral_nonneg fun p => (amp_bounds hξ hg hg' (u p.1 ω p.2).coe_nonneg).1))

theorem jensen (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hq : 1 < q)
    (u : Paths.Field Ω) (ω : Ω) (i : Integrable (fun p => b ξ γ u (ω,p)) area)
    (j : Integrable (fun p => b ξ γ u (ω,p)^q) area) :
    (total ξ γ u ω)^q ≤ mean (fun p => b ξ γ u p^q) ω := by
  haveI : NeZero area := ⟨fun hz => by
    have e := area_mass
    rw [hz] at e
    norm_num [measureReal_def] at e⟩
  have hcont : Continuous (fun x : ℝ => x^q) :=
    continuous_id.rpow_const fun _ => Or.inr (zero_le_one.trans hq.le)
  have h := (convexOn_rpow hq.le).map_average_le hcont.continuousOn isClosed_Ici
    (ae_of_all area fun p => (show b ξ γ u (ω,p) ∈ Ici (0:ℝ) from
      (amp_bounds hξ hg hg' (u p.1 ω p.2).coe_nonneg).1)) i j
  simp only [average_eq,area_mass,smul_eq_mul,one_div,inv_inv] at h
  have hnn : 0 ≤ mean (b ξ γ u) ω := mul_nonneg (by norm_num)
    (integral_nonneg fun p => (amp_bounds hξ hg hg' (u p.1 ω p.2).coe_nonneg).1)
  have hx : total ξ γ u ω ≤ mean (b ξ γ u) ω := by rw [scale]; linarith
  exact (rpow_le_rpow (total_nn hξ hg hg' u ω) hx (zero_le_one.trans hq.le)).trans h

theorem weighted (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hu : Paths.PredictableField F.predictable u)
    (i : Integrable (fld u) (P.prod area))
    (j : Integrable (fun p => (fld u p)^q) (P.prod area)) (X : Ω → ℝ) :
    ∀ᵐ ω ∂P, tilt X ω * (total ξ γ u ω)^q ≤
      γ * mean (fun p => (fld u p)^q) ω + (1-γ)*(tilt X ω)^((1-γ)⁻¹) := by
  have hq' := zero_lt_one.trans hq
  have ib := b_int hξ hg.le hg'.le hu i
  have iq := bpow_int hξ hg.le hg'.le hq' hu j
  filter_upwards [ib.prod_right_ae,iq.prod_right_ae,j.prod_right_ae] with ω hi hj huq
  have hl : 0 ≤ tilt X ω := (exp_pos _).le
  have bnd := mul_le_mul_of_nonneg_left (jensen hξ hg.le hg'.le hq u ω hi hj) hl
  let k := (1-γ)*(tilt X ω)^((1-γ)⁻¹)
  have ik : Integrable (fun _ : XY => k) area := integrable_const _
  have h := integral_mono (hj.const_mul (tilt X ω)) ((huq.const_mul γ).add ik)
    (fun p => gaussian_weighted hξ hg hg' hq'.le (u p.1 ω p.2).coe_nonneg hl)
  simp only [Pi.add_apply] at h
  rw [integral_add (huq.const_mul γ) ik,integral_const_mul,integral_const_mul,
    integral_const,area_mass,smul_eq_mul] at h
  refine bnd.trans ?_
  unfold mean
  dsimp only [k] at h
  linarith only [h]

def multiplier (γ d R : ℝ) := 2*(R/(d^γ/2))

theorem lower_path (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hd : 0 < d) (hr : 0 < R) (hs : ξ^γ ≤ d^γ/2)
    (u : Paths.Field Ω) (ω η : Ω)
    (h : ∀ᵐ p ∂area, fld u (ω,p) ≤ fld u (η,p))
    (i : Integrable (fun p => fld u (ω,p)) area)
    (j : Integrable (fun p => fld u (ω,p)^q) area)
    (ib : Integrable (fun p => b ξ γ u (η,p)) area) :
    mean (fld u) ω ≤ d + tailFactor q R * mean (fun p => fld u p^q) ω +
      multiplier γ d R * total ξ γ u η := by
  let c := tailFactor q R
  let r := R/(d^γ/2)
  have hp := half_pos (rpow_pos_of_pos hd γ)
  have id : Integrable (fun _ : XY => d) area := integrable_const _
  have l : (fun p => fld u (ω,p)) ≤ᵐ[area]
      (fun _ => d) + c • (fun p => fld u (ω,p)^q) + r • (fun p => b ξ γ u (η,p)) := by
    filter_upwards [h] with p hle
    have ha : 0 ≤ b ξ γ u (η,p) := (amp_bounds hξ hg.le hg'.le (u p.1 η p.2).coe_nonneg).1
    have h1 : 0 ≤ r * b ξ γ u (η,p) := mul_nonneg (div_pos hr hp).le ha
    have h2 : 0 ≤ c * fld u (ω,p)^q := mul_nonneg (inv_nonneg.mpr (rpow_nonneg hr.le _))
      (rpow_nonneg (u p.1 ω p.2).coe_nonneg _)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases lt_or_ge (fld u (ω,p)) d with hx|hx
    · linarith only [h1,h2,hx]
    rcases lt_or_ge R (fld u (ω,p)) with hy|hy
    · have ht : fld u (ω,p) ≤ c * fld u (ω,p)^q := cut_tail hq hr hy
      linarith only [h1,ht,hd]
    have ht : R ≤ r*b ξ γ u (η,p) :=
      (show r * (d^γ/2) = R from div_mul_cancel₀ _ hp.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (amp_floor hξ hg.le hd hs (hx.trans hle)) (div_pos hr hp).le)
    linarith only [hd,hy,ht,h2]
  have k := integral_mono_ae i ((id.add (j.smul c)).add (ib.smul r)) l
  change _ ≤ ∫ p, ((fun _ : XY => d) + c • (fun p => fld u (ω,p)^q)) p +
    (r • (fun p => b ξ γ u (η,p))) p ∂area at k
  rw [integral_add (id.add (j.smul c)) (ib.smul r)] at k
  simp only [Pi.add_apply] at k
  rw [integral_add id (j.smul c),
    integral_const,area_mass] at k
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul] at k
  rw [scale]
  unfold mean multiplier
  dsimp only [c,r] at k
  linarith only [k]

#print axioms scale
#print axioms jensen
#print axioms weighted
#print axioms lower_path
end DS5.Gauss
