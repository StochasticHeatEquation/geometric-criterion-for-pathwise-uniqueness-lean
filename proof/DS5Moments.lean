import DS5Marks
import DS5Edited
import Unified.Theory09.MarkComp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities

/-! Local edited sources. Separate the conditional moment estimates at a
    uniformly sampled time-space location from the Campbell identity for
    the first atom. No positive success probability is assumed. -/
noncomputable section
open MeasureTheory Set Filter Real Unified Unified.Stable
open scoped NNReal ENNReal
namespace DS5.Moments
open DS5.Marks
set_option maxHeartbeats 1250000

def box : Set (ℝ × ℝ) := Icc (1/4) (1/2) ×ˢ Icc (-(1/4)) (1/4)

def amp (ξ γ r : ℝ) := (max r 0 + ξ)^γ - ξ^γ

theorem amp_eq {A : Set ℝ} {y : ℝ} (hy : y ∈ A) (ξ γ : ℝ) (r : ℝ≥0) :
    DS5.Edited.coeff A ξ γ y r = amp ξ γ r := by
  simp [DS5.Edited.coeff,amp,hy,max_eq_left r.coe_nonneg]

theorem amp_bounds {ξ γ r : ℝ} (hx : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hr : 0 ≤ r) :
    0 ≤ amp ξ γ r ∧ amp ξ γ r ≤ r^γ := by
  rw [amp,max_eq_left hr]
  exact ⟨sub_nonneg.mpr (rpow_le_rpow hx (le_add_of_nonneg_left hr) hg),
    sub_le_iff_le_add.mpr (rpow_add_le_add_rpow hr hx hg hg')⟩

theorem amp_floor {ξ γ d u : ℝ} (hx : 0 ≤ ξ) (hg : 0 ≤ γ) (hd : 0 < d)
    (hs : ξ^γ ≤ d^γ/2) (hu : d ≤ u) : d^γ/2 ≤ amp ξ γ u := by
  have h := rpow_le_rpow hd.le (hu.trans
    ((le_max_left u 0).trans (le_add_of_nonneg_right hx))) hg
  unfold amp
  linarith

/-- The density for the Gaussian translation can be correlated with the
    original field. Exponents are chosen to use its 1/(1-γ) moment. -/
theorem gaussian_weighted {ξ γ q r L : ℝ}
    (hx : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hl : 0 ≤ L) :
    L * (amp ξ γ r)^q ≤ γ * r^q + (1-γ) * L^((1-γ)⁻¹) := by
  have hb := amp_bounds hx hg.le hg'.le hr
  have h := geom_mean_le_arith_mean2_weighted hg.le (sub_nonneg.mpr hg'.le)
    (rpow_nonneg hr q) (rpow_nonneg hl ((1-γ)⁻¹)) (by ring)
  rw [rpow_inv_rpow hl (sub_pos.mpr hg').ne',← rpow_mul hr,mul_comm q γ,
    rpow_mul hr,mul_comm _ L] at h
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hb.1 hb.2 hq) hl).trans h

/-- Exact source at the first point. The absent case does not inspect z. -/
def firstSource (a : Index) (ε : ℝ) (present : Prop) (z b : ℝ) : ℝ := by
  classical
  exact if present ∧ cdf a ε z < 1/2 then b * (raiseMark a ε z - z) else 0

def picked (a : Index) (ε : ℝ) (present : Prop) (z b : ℝ) : ℝ := by
  classical
  exact if present ∧ cdf a ε z < 1/2 then b else 0

theorem first_bounds (a : Index) {ε q z b : ℝ} (he : 0 < ε) (hq : 0 < q)
    {present : Prop} (hz : present → z ∈ Marks.band ε) (hb : present → 0 ≤ b) :
    gap a ε * picked a ε present z b ≤ firstSource a ε present z b ∧
    (firstSource a ε present z b)^q ≤ ε^q * picked a ε present z (b^q) := by
  classical
  by_cases h : present ∧ cdf a ε z < 1/2
  · obtain ⟨_,_,hl,hu⟩ := raised_bounds a he (hz h.1) h.2
    have hp := (gap_pos a he).le.trans hl
    simp only [firstSource,picked,if_pos h,mul_rpow (hb h.1) hp]
    constructor
    · rw [mul_comm (gap a ε)]
      exact mul_le_mul_of_nonneg_left hl (hb h.1)
    · rw [mul_comm (ε^q)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hp hu hq.le) (rpow_nonneg (hb h.1) _)
  · simp only [firstSource,picked,if_neg h,mul_zero,zero_rpow hq.ne',le_refl,and_self]

/-- A lower bound on the truncated first moment can be obtained from a
    positive mean and the q-moment, without a lower-tail hypothesis. -/
theorem cut_tail {q R x : ℝ} (hq : 1 < q) (hR : 0 < R) (hx : R < x) :
    x ≤ (R^(q-1))⁻¹ * x^q := by
  have h0 := hR.trans hx
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (rpow_pos_of_pos hR _)).mpr
  calc
    _ ≤ x * x^(q-1) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hR.le hx.le (sub_nonneg.mpr hq.le)) h0.le
    _ = x^q := by rw [mul_comm,← rpow_add_one h0.ne',sub_add_cancel]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Ω → ℝ} {q R d ξ γ : ℝ}

def flag (B : Set Ω) := B.indicator (fun _ => (1:ℝ))

/-- U can be evaluated on the product with an independent point sampled
    uniformly in box. B is the event of an earlier mark, or empty. -/
theorem active_floor {G : MeasurableSpace Ω} (hm : G ≤ m) (hd : 0 < d) (hR : 0 < R)
    (hq : 1 < q) (hx : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hs : ξ^γ ≤ d^γ/2) (hU : Measurable[m] U) (nn : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (iu : Integrable U P) (iq : Integrable (fun ω => (U ω)^q) P)
    {B : Set Ω} (mb : MeasurableSet[m] B)
    (ia : Integrable (Bᶜ.indicator (fun ω => amp ξ γ (U ω))) P)
    (mean : ∀ᵐ ω ∂P, 4*d ≤ P[U | G] ω)
    (tail : ∀ᵐ ω ∂P, (R^(q-1))⁻¹ * P[(fun x => (U x)^q) | G] ω ≤ d)
    (earlier : ∀ᵐ ω ∂P, R * P[flag B | G] ω ≤ d) :
    ∀ᵐ ω ∂P, (d^γ/2)*(d/R) ≤
      P[Bᶜ.indicator (fun x => amp ξ γ (U x)) | G] ω := by
  classical
  let A := {ω | d ≤ U ω}
  let V := fun x => (U x)^q
  let H := Bᶜ.indicator (fun x => amp ξ γ (U x))
  let c := (R^(q-1))⁻¹
  let b := d^γ/2
  have ma : MeasurableSet[m] A := measurableSet_le measurable_const hU
  have iA : Integrable (flag A) P := (integrable_const _).indicator ma
  have iB : Integrable (flag B) P := (integrable_const _).indicator mb
  have iD : Integrable (fun _ : Ω => d) P := integrable_const _
  have hb : 0 < b := half_pos (rpow_pos_of_pos hd γ)
  have bound : U ≤ᵐ[P] (fun _ => d) + R • flag A + c • V := by
    filter_upwards [nn] with ω ho
    have h₀ : 0 ≤ c * V ω :=
      mul_nonneg (inv_nonneg.mpr (rpow_nonneg hR.le _)) (rpow_nonneg ho _)
    by_cases h : ω ∈ A
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,flag,indicator_of_mem h,mul_one]
      rcases le_or_gt (U ω) R with hle|hlt
      · linarith
      · have ht : U ω ≤ c * V ω := cut_tail hq hR hlt
        linarith
    · have hlt : U ω < d := not_le.mp h
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,flag,indicator_of_notMem h,mul_zero]
      linarith
  have small : b • (flag A - flag B) ≤ᵐ[P] H := by
    filter_upwards [nn] with ω ho
    have hn := (amp_bounds hx hg hg' ho).1
    by_cases x : ω ∈ A
    · have h : b ≤ amp ξ γ (U ω) := amp_floor hx hg hd hs x
      by_cases y : ω ∈ B <;> simp [H,flag,x,y,h]
    · by_cases y : ω ∈ B <;> simp [H,flag,x,y,hn,hb.le]
  filter_upwards [mean,tail,earlier,condExp_mono (m:=G) iu ((iD.add (iA.smul R)).add
      (iq.smul c)) bound,condExp_add (iD.add (iA.smul R)) (iq.smul c) G,
    condExp_add iD (iA.smul R) G,condExp_smul (μ:=P) R (flag A) G,
    condExp_smul (μ:=P) c V G,condExp_mono (m:=G) ((iA.sub iB).smul b) ia small,
    condExp_smul (μ:=P) b (flag A - flag B) G,condExp_sub iA iB G]
    with ω hmean htail hear hle ha hD hA hV hsmall he hsub
  rw [ha,Pi.add_apply,hD,Pi.add_apply,condExp_const hm,hA,hV,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hle
  rw [he,Pi.smul_apply,smul_eq_mul,hsub,Pi.sub_apply] at hsmall
  change c * P[V | G] ω ≤ d at htail
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) hsmall
  exact (div_le_iff₀ hR).mpr (by linarith only [hmean,htail,hear,hle])

open Unified.Theory09 Unified.Stable.Laplace
variable {F : Filtration ℝ≥0 m} {a : Index} {D : MarkedPRM a P F}
  {θ : Ω → ℝ≥0} {T : ℝ≥0} {v : Ω × Point → ℝ}

theorem initial_event {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | p.2 ∈ A} := by
  have e : {p : ℝ≥0 × Ω | p.2 ∈ A} =
      (({⊥} : Set ℝ≥0) ×ˢ A) ∪ (Ioi (0:ℝ≥0) ×ˢ A) := by
    ext p
    rcases (show (0:ℝ≥0) ≤ p.1 from bot_le).eq_or_lt with h|h
    · simp [← h]
    · simp [h]
  rw [e]
  exact (measurableSet_predictable_singleton_bot_prod (𝓕:=F) hA).union
    (measurableSet_predictable_Ioi_prod (𝓕:=F) hA)

theorem mask_pred (hv : MarkedPredictable F v) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    MarkedPredictable F ((Prod.fst ⁻¹' A).indicator v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ × ℝ | p.1.2 ∈ A} :=
    measurable_fst (initial_event (F:=F) hA)
  unfold MarkedPredictable at hv ⊢
  exact Measurable.indicator hv h

/-- Includes the atom at the stopping instant. θ may be the first time
    in the band capped by a deterministic endpoint. -/
theorem conditional_bill (D : MarkedPRM a P F) (hv : MarkedPredictable F v)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hi : (∫⁻ ω, ∫⁻ p in before (θ ω), ‖v (ω,p)‖ₑ ∂intensity a ∂P) < ∞) :
    let A := fun ω p => v (ω,p)
    Integrable (markBill D.N θ A) P ∧
    Integrable (markBill (fun _ => intensity a) θ A) P ∧
    P[markBill D.N θ A | F 0] =ᵐ[P] P[markBill (fun _ => intensity a) θ A | F 0] := by
  let A := fun ω p => v (ω,p)
  obtain ⟨iN,iν,-⟩ := bill_compensation D hv hθ ht (A:=A)
    (ae_of_all _ fun _ _ _ => rfl) hi
  refine ⟨iN,iν,ae_eq_condExp_of_forall_setIntegral_eq (F.le 0) iν
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable⟩
  intro B hb _
  rw [setIntegral_condExp (F.le 0) iN hb]
  let u := (Prod.fst ⁻¹' B).indicator v
  let g := fun ω p => u (ω,p)
  have hi' : (∫⁻ ω, ∫⁻ p in before (θ ω), ‖u (ω,p)‖ₑ ∂intensity a ∂P) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun p => ?_) hi
    by_cases hx : ω ∈ B <;> simp [u,hx]
  have h := (bill_compensation D (mask_pred hv hb) hθ ht (A:=g)
    (ae_of_all _ fun _ _ _ => rfl) hi').2.2
  have e (M : Ω → Measure Point) : markBill M θ g = B.indicator (markBill M θ A) := by
    funext ω
    by_cases hx : ω ∈ B <;> simp [markBill,g,A,u,hx]
  rw [e,e,integral_indicator (F.le 0 _ hb),integral_indicator (F.le 0 _ hb)] at h
  exact h

/-- Conditional moments of the *actual* first-point source reduce to two
    stopped predictable reads. No transfer is needed on an absent point. -/
theorem first_moments {G : MeasurableSpace Ω} (a : Index) {ε : ℝ} (he : 0 < ε) (hq : 0 < q)
    (C : Set Ω) (Z W : Ω → ℝ)
    (present : ∀ᵐ ω ∂P, ω ∈ C → Z ω ∈ Marks.band ε ∧ 0 ≤ W ω)
    (i₁ : Integrable (fun ω => picked a ε (ω ∈ C) (Z ω) (W ω)) P)
    (i₂ : Integrable (fun ω => picked a ε (ω ∈ C) (Z ω) ((W ω)^q)) P)
    (is₁ : Integrable (fun ω => firstSource a ε (ω ∈ C) (Z ω) (W ω)) P)
    (is₂ : Integrable (fun ω => (firstSource a ε (ω ∈ C) (Z ω) (W ω))^q) P) :
    let S := fun ω => firstSource a ε (ω ∈ C) (Z ω) (W ω)
    let X := fun ω => picked a ε (ω ∈ C) (Z ω) (W ω)
    let Y := fun ω => picked a ε (ω ∈ C) (Z ω) ((W ω)^q)
    ∀ᵐ ω ∂P, gap a ε * P[X | G] ω ≤ P[S | G] ω ∧
      P[(fun x => S x^q) | G] ω ≤ ε^q * P[Y | G] ω := by
  let X := fun ω => picked a ε (ω ∈ C) (Z ω) (W ω)
  let Y := fun ω => picked a ε (ω ∈ C) (Z ω) ((W ω)^q)
  have b := present.mono fun ω h => first_bounds a he hq
    (present:=ω ∈ C) (z:=Z ω) (b:=W ω) (fun k => (h k).1) (fun k => (h k).2)
  filter_upwards [condExp_mono (m:=G) (i₁.smul (gap a ε)) is₁ (b.mono fun _ h => h.1),
    condExp_mono (m:=G) is₂ (i₂.smul (ε^q)) (b.mono fun _ h => h.2),
    condExp_smul (μ:=P) (gap a ε) X G,condExp_smul (μ:=P) (ε^q) Y G]
    with ω hl hu h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul] at hl
  rw [h₂,Pi.smul_apply,smul_eq_mul] at hu
  exact ⟨hl,hu⟩

#print axioms amp_eq
#print axioms amp_bounds
#print axioms amp_floor
#print axioms gaussian_weighted
#print axioms first_bounds
#print axioms cut_tail
#print axioms active_floor
#print axioms initial_event
#print axioms mask_pred
#print axioms conditional_bill
#print axioms first_moments
end DS5.Moments
