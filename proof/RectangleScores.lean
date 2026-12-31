import RectangleConditional
import Unified.DotTakeover.AdaptedSuccessWeights
open MeasureTheory Finset Group01.SuccessWeights
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*} [DecidableEq ι] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b r a : ℝ} {N : ℕ}

def coef (b r : ℝ) := max (max 1 (b^(-r))) ((2:ℝ)^r)
def timeCost (b r h : ℝ) (t v : ℝ≥0) :=
  coef b r * h^((3:ℝ)/2) * ((t:ℝ)-v)^(-r)

theorem scores (F : Filtration ℝ≥0 m) (t : ℝ≥0) (ht : 1 ≤ (t:ℝ)) (ht' : (t:ℝ) ≤ 2)
    (hb : 0 < b) (hb' : b < 1) (hr : 0 < r) (hn : 1 ≤ N)
    (ha : a ≤ 3/2-r)
    (A : ℕ → Set Ω) (hA : ∀ i ≤ N, MeasurableSet[F (clock b t i)] (A i))
    (hl : ∀ i < N, ∀ᵐ z ∂P.restrict (prefixEvent A i), b^r ≤ prob P F b t A i z) :
    let h := b^N
    ∃ X : Ω → ℝ, Measurable[F (t-h.toNNReal)] X ∧
      (∀ z, 0 ≤ X z ∧ X z ≤ h^a) ∧ (∀ z, 0 < X z → z ∈ prefixEvent A N) ∧
      (∫ z, X z ∂P) = P.real (A 0) * h^((3:ℝ)/2) ∧
      ∀ v : ℝ≥0, v ≤ t-h.toNNReal → P[X | F v] ≤ᵐ[P] fun _ => timeCost b r h t v := by
  let h := b^N
  let d := h^((3:ℝ)/2-r)
  have hp : 0 < h := pow_pos hb N
  have hu : h ≤ 1 := pow_le_one₀ hb.le hb'.le
  have hd : 0 < d := by unfold d; positivity
  have eq : d * h^r = h^((3:ℝ)/2) := by
    unfold d
    rw [← Real.rpow_add hp,sub_add_cancel]
  have hs : h.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr (hu.trans ht)
  have he : clock b t N = t - h.toNNReal := by
    apply NNReal.eq
    rw [clock_value hb hb' ht,NNReal.coe_sub hs,Real.coe_toNNReal _ hp.le]
  obtain ⟨hm,_,ho,hw,hi,hc⟩ := adapted_success_weights P F (by norm_num : (1:ℝ) ≤ 2)
    hb hb' hr hn ht ht' A hA hl
  let W := weight A (prob P F b t A) (b^r) N
  let X := fun z => d * max 0 (min 1 (W z))
  have hx : X =ᵐ[P] d • W := by
    filter_upwards [hw] with z hz
    change d * max 0 (min 1 (W z)) = d * W z
    rw [min_eq_right hz.2,max_eq_right hz.1]
  refine ⟨X,?_,?_,?_,?_,?_⟩
  · rw [← he]
    exact (measurable_const (a:=d)).mul ((measurable_const (a:=(0:ℝ))).max ((measurable_const (a:=(1:ℝ))).min hm))
  · intro z
    refine ⟨mul_nonneg hd.le (le_max_left ..),?_⟩
    exact (mul_le_of_le_one_right hd.le (max_le zero_le_one (min_le_left ..))).trans
      (Real.rpow_le_rpow_of_exponent_ge hp hu ha)
  · intro z hz
    by_contra hno
    have h0 : W z = 0 := ho z hno
    simp [X,h0] at hz
  · rw [integral_congr_ae hx]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    change d * (∫ z, W z ∂P) = _
    rw [show (∫ z, W z ∂P) = P.real (A 0) * h^r from hi, mul_left_comm, eq]
  · intro v hv
    have hv' : (v:ℝ) ≤ t - b^N := by
      have h' : (v:ℝ) ≤ ((t-h.toNNReal : ℝ≥0):ℝ) := hv
      rw [NNReal.coe_sub hs,Real.coe_toNNReal _ hp.le] at h'
      exact h'
    have hcond := hc v v.val_nonneg hv'
    rw [Real.toNNReal_coe] at hcond
    filter_upwards [condExp_congr_ae (m:=F v) hx,condExp_smul (μ:=P) d W (F v),hcond] with z h1 h2 h3
    rw [h1,h2,Pi.smul_apply,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h3 hd.le).trans_eq ?_
    change d * (coef b r * h^r * ((t:ℝ)-v)^(-r)) = coef b r * h^((3:ℝ)/2) * ((t:ℝ)-v)^(-r)
    rw [← mul_assoc,mul_left_comm d,eq]

#print axioms scores
end RectangleScreen
