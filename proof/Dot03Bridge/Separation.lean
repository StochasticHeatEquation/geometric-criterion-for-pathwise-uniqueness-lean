import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Real MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Dot03Separation

private def gain (d x : ℝ) := arctan (x+d) - arctan x

private theorem gain_pos {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 < gain d x :=
  sub_pos.mpr (arctan_strictMono (by linarith))

private theorem gain_anti {d : ℝ} (hd : 0 < d) : AntitoneOn (gain d) (Set.Ici 0) := by
  have he (x : ℝ) (hx : 0 ≤ x) : gain d x = arctan (d / (1+(x+d)*x)) := by
    unfold gain
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by nlinarith : (x+d)*(-x) < 1)]
    congr 1
    ring_nf
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rw [he x hx, he y hy]
  apply arctan_mono
  exact div_le_div_of_nonneg_left hd.le (by positivity)
    (by nlinarith [mul_le_mul (show x+d ≤ y+d by linarith) h hx (show 0 ≤ y+d by positivity)])

/-- With a = c/(4S), b = S/(cK), the loss in expectation is at most c/2.
On V > K, the square (cW - 2S)^2 bounds W by a W^2 + b K. -/
private theorem gain_from_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V W : Ω → ℝ} {m B c d : ℝ}
    (hv : ∀ᵐ x ∂P, 0 ≤ V x) (hw : ∀ᵐ x ∂P, 0 ≤ W x)
    (iv : Integrable V P) (iw : Integrable W P)
    (i2 : Integrable (fun x => W x ^ 2) P)
    (hm : (∫ x, V x ∂P) ≤ m) (hc : 0 < c) (hd : 0 < d)
    (hwc : c ≤ ∫ x, W x ∂P) (hb : (∫ x, W x ^ 2 ∂P) ≤ B ^ 2) :
    let K := 1 + 4 * B ^ 2 * m / c ^ 2
    0 < c / 2 * gain d K ∧
    c / 2 * gain d K ≤ ∫ x, W x * gain d (V x) ∂P := by
  intro K
  have hm0 := (integral_nonneg_of_ae hv).trans hm
  have hk : 0 < K := by unfold K; positivity
  let S := B^2 + c^2 / (4*(m+1))
  have hs : 0 < S := by unfold S; positivity
  let a := c/(4*S)
  let b := S/(c*K)
  have ha : 0 < a := by unfold a; positivity
  have hbp : 0 < b := by unfold b; positivity
  have h1 : a * B^2 ≤ c/4 := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : B^2 ≤ S := by unfold S; exact le_add_of_nonneg_right (by positivity)
    nlinarith
  have h2 : b*m ≤ c/4 := by
    unfold b
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have haux : c^2 / (4*(m+1)) * (4*m) ≤ c^2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg c]
    have he : c^2 * K = c^2 + 4*B^2*m := by
      unfold K
      field_simp
    unfold S
    linarith
  have ig : Integrable (fun x => W x * gain d (V x)) P := by
    refine (iw.mul_const (π/2)).mono' ?_ ?_
    · exact iw.aestronglyMeasurable.mul
        ((continuous_arctan.comp ((continuous_id : Continuous (fun z : ℝ => z)).add (continuous_const (y := d))) |>.sub
         continuous_arctan).comp_aestronglyMeasurable iv.aestronglyMeasurable)
    · filter_upwards [hv,hw] with x hx hy
      rw [Real.norm_of_nonneg (mul_nonneg hy (gain_pos hd _).le)]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (arctan_nonneg.mpr hx)).trans (arctan_lt_pi_div_two _).le) hy
  have hg := gain_pos hd K
  refine ⟨by positivity, ?_⟩
  have iwa : Integrable (fun x => W x - a * W x ^ 2) P := iw.sub (i2.const_mul a)
  have il := iwa.sub (iv.const_mul b)
  have step : ∀ᵐ x ∂P,
      (W x - a * W x ^ 2 - b * V x) * gain d K ≤ W x * gain d (V x) := by
    filter_upwards [hv,hw] with x hx hy
    by_cases h : V x ≤ K
    · exact mul_le_mul_of_nonneg_right
        (show W x - a * W x ^ 2 - b * V x ≤ W x by
          nlinarith [mul_nonneg ha.le (sq_nonneg (W x)), mul_nonneg hbp.le hx]) hg.le
        |>.trans (mul_le_mul_of_nonneg_left (gain_anti hd hx hk.le h) hy)
    · have hsq : W x ≤ a * W x ^ 2 + b * K := by
        have he : b * K = S / c := by unfold b; field_simp
        rw [he]
        unfold a
        field_simp
        nlinarith [sq_nonneg (c * W x - 2*S)]
      exact (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hbp.le]) hg.le).trans
          (mul_nonneg hy (gain_pos hd _).le)
  have h := integral_mono_ae (il.mul_const (gain d K)) ig step
  simp only [Pi.sub_apply, integral_mul_const] at h
  rw [integral_sub iwa (iv.const_mul b),
    integral_sub iw (i2.const_mul a), integral_const_mul, integral_const_mul] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ hg.le
  linarith [mul_le_mul_of_nonneg_left hb ha.le, mul_le_mul_of_nonneg_left hm hbp.le]


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V D W : Ω → ℝ} {n : ℕ}
    {m B c d L M δ : ℝ}

/-- The extension of T away from its domain is never used. Indicators of success
are represented by their measurable sets. The transport law is unnormalized. -/
structure Edit (P : Measure Ω) (V : Ω → ℝ) (d L : ℝ) where
  C : Set Ω
  C' : Set Ω
  plus : Set Ω
  minus : Set Ω
  T : Ω → Ω
  b : Ω → ℝ
  density : Ω → ℝ
  mc : MeasurableSet C
  mc' : MeasurableSet C'
  mp : MeasurableSet plus
  mm : MeasurableSet minus
  sp : plus ⊆ C
  sm : minus ⊆ C'
  bij : BijOn T C C'
  meas : AEMeasurable T (P.restrict C)
  mb : Measurable b
  nonneg : ∀ x, 0 ≤ b x
  md : Measurable density
  bd : ∀ᵐ x ∂P, density x ∈ Icc 0 L
  supp : ∀ᵐ x ∂P, x ∉ C' → density x = 0
  law : (P.restrict C).map T = P.withDensity (fun x => ENNReal.ofReal (density x))
  keep : ∀ᵐ x ∂P.restrict C, b (T x) = b x ∧ (T x ∈ minus ↔ x ∈ plus)
  rise : ∀ᵐ x ∂P.restrict C, x ∈ plus → V x + d ≤ V (T x)

def Edit.wp (e : Edit P V d L) := e.plus.indicator e.b
def Edit.wm (e : Edit P V d L) := e.minus.indicator e.b
def Wp (E : Fin n → Edit P V d L) (x : Ω) := ∑ i, (E i).wp x
def Wm (E : Fin n → Edit P V d L) (x : Ω) := ∑ i, (E i).wm x
def Osc (e : Edit P V d L) (D : Ω → ℝ) (δ : ℝ) : Prop :=
  ∀ᵐ x ∂P.restrict e.C, x ∈ e.plus → |D (e.T x) - D x| ≤ δ
def err (V D : Ω → ℝ) (x : Ω) := |arctan (V x) - D x|

theorem Edit.posp (e : Edit P V d L) (x : Ω) : 0 ≤ e.wp x := by
  by_cases h : x ∈ e.plus <;> simp [Edit.wp,h,e.nonneg]
theorem Edit.posm (e : Edit P V d L) (x : Ω) : 0 ≤ e.wm x := by
  by_cases h : x ∈ e.minus <;> simp [Edit.wm,h,e.nonneg]
theorem posp (E : Fin n → Edit P V d L) (x : Ω) : 0 ≤ Wp E x :=
  Finset.sum_nonneg fun i _ => (E i).posp x
theorem posm (E : Fin n → Edit P V d L) (x : Ω) : 0 ≤ Wm E x :=
  Finset.sum_nonneg fun i _ => (E i).posm x

private theorem err_meas (v : Measurable V) (a : Measurable D) : Measurable (err V D) :=
  continuous_abs.measurable.comp ((continuous_arctan.measurable.comp v).sub a)

private theorem err_bd (h : ∀ x, |D x| ≤ M) (V : Ω → ℝ) (x : Ω) :
    err V D x ≤ π/2 + M :=
  (abs_sub _ _).trans (add_le_add
    (abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩) (h x))

private theorem weighted {f : Ω → ℝ} (iw : Integrable W P) (hw : ∀ x, 0 ≤ W x)
    (mf : AEMeasurable f P) (hf : ∀ x, |f x| ≤ M) :
    Integrable (fun x => W x * f x) P := by
  refine (iw.mul_const M).mono' (iw.aestronglyMeasurable.mul mf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (hf x) (hw x)

private theorem int_err (v : Measurable V) (a : Measurable D) (h : ∀ x, |D x| ≤ M)
    (iw : Integrable W P) (hw : ∀ x, 0 ≤ W x) :
    Integrable (fun x => W x * err V D x) P :=
  weighted (M := π/2+M) iw hw (err_meas v a).aemeasurable (fun x => by
    rw [abs_of_nonneg (show 0 ≤ err V D x from abs_nonneg _)]; exact err_bd h V x)

private theorem int_gain (v : Measurable V) (d : ℝ)
    (iw : Integrable W P) (hw : ∀ x, 0 ≤ W x) :
    Integrable (fun x => W x * gain d (V x)) P := by
  refine weighted (M := π/2+π/2) iw hw
    (((continuous_arctan.measurable.comp (v.add_const d)).sub
      (continuous_arctan.measurable.comp v)).aemeasurable) ?_
  intro x
  have h (r : ℝ) : |arctan r| ≤ π/2 :=
    abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

private theorem transport (e : Edit P V d L)
    (v : Measurable V) (a : Measurable D) (h : ∀ x, |D x| ≤ M)
    (im : Integrable e.wm P) :
    (∫ x in e.C, e.wp x * err V D (e.T x) ∂P) ≤ L * ∫ y, e.wm y * err V D y ∂P := by
  let f y := e.wm y * err V D y
  have mf : Measurable f := (e.mb.indicator e.mm).mul (err_meas v a)
  have fi : Integrable f P := int_err v a h im e.posm
  have pf (y) : 0 ≤ f y := mul_nonneg (e.posm y) (abs_nonneg _)
  calc
    _ = ∫ y, f y ∂(P.restrict e.C).map e.T := by
      rw [integral_map e.meas mf.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [e.keep] with x hx
      have eq : e.wp x = e.wm (e.T x) := by
        by_cases hx' : x ∈ e.plus
        · rw [Edit.wp,Edit.wm,indicator_of_mem hx',indicator_of_mem (hx.2.mpr hx'),hx.1]
        rw [Edit.wp,Edit.wm,indicator_of_notMem hx',indicator_of_notMem (mt hx.2.mp hx')]
      exact congrArg (· * err V D (e.T x)) eq
    _ ≤ ∫ y, L * f y ∂P := by
      rw [e.law,integral_withDensity_eq_integral_toReal_smul e.md.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_mono_of_nonneg (ae_of_all _ fun y =>
        mul_nonneg ENNReal.toReal_nonneg (pf y)) (fi.const_mul L) ?_
      filter_upwards [e.bd] with y hy
      simpa only [smul_eq_mul,ENNReal.toReal_ofReal hy.1] using
        (mul_le_mul_of_nonneg_right hy.2 (pf y))
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 600000 in
private theorem single (e : Edit P V d L)
    (v : Measurable V) (a : Measurable D) (h : ∀ x, |D x| ≤ M)
    (ip : Integrable e.wp P) (im : Integrable e.wm P) (os : Osc e D δ) :
    (∫ x, e.wp x * gain d (V x) ∂P) ≤
      (∫ x, e.wp x * err V D x ∂P) + (∫ x, e.wp x * δ ∂P) +
        L * ∫ x, e.wm x * err V D x ∂P := by
  have i1 := int_gain v d ip e.posp
  have i2 := int_err v a h ip e.posp
  have i3 := ip.mul_const δ
  have i4 : Integrable (fun x => e.wp x * err V D (e.T x)) (P.restrict e.C) :=
    weighted ip.integrableOn e.posp ((err_meas v a).comp_aemeasurable e.meas)
      (M := π/2+M) (fun x => by
        rw [abs_of_nonneg (show 0 ≤ err V D (e.T x) from abs_nonneg _)]; exact err_bd h V _)
  have le : (∫ x in e.C, e.wp x * gain d (V x) - e.wp x * err V D x - e.wp x * δ ∂P) ≤
      ∫ x in e.C, e.wp x * err V D (e.T x) ∂P := by
    refine integral_mono_ae ((i1.sub i2).sub i3).integrableOn i4 ?_
    filter_upwards [e.rise,os] with x hr ho
    by_cases hx : x ∈ e.plus
    · have u : gain d (V x) - err V D x - δ ≤ err V D (e.T x) := by
        unfold gain err
        linarith [arctan_mono (hr hx),le_abs_self (arctan (V (e.T x)) - D (e.T x)),
          neg_le_abs (arctan (V x) - D x),le_abs_self (D (e.T x)-D x),ho hx]
      simpa only [mul_sub] using mul_le_mul_of_nonneg_left u (e.posp x)
    simp [Edit.wp,hx]
  have ipair : Integrable (fun x => e.wp x * gain d (V x) - e.wp x * err V D x) P :=
    i1.sub i2
  have hs : ∀ x, x ∉ e.C →
      e.wp x * gain d (V x) - e.wp x * err V D x - e.wp x * δ = 0 := by
    intro x hx
    have h0 : x ∉ e.plus := fun hx' => hx (e.sp hx')
    simp [Edit.wp,h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=e.C)
    (f:=fun x => e.wp x * gain d (V x) - e.wp x * err V D x - e.wp x * δ) hs,
    integral_sub ipair i3,integral_sub i1 i2] at le
  linarith [transport e v a h im]

set_option maxHeartbeats 600000 in
private theorem aggregate (E : Fin n → Edit P V d L)
    (v : Measurable V) (a : Measurable D) (h : ∀ x, |D x| ≤ M)
    (ip : Integrable (Wp E) P) (im : Integrable (Wm E) P) (os : ∀ i, Osc (E i) D δ) :
    (∫ x, Wp E x * gain d (V x) ∂P) ≤
      (∫ x, Wp E x * err V D x ∂P) + (∫ x, Wp E x ∂P) * δ +
        L * ∫ x, Wm E x * err V D x ∂P := by
  have p (i) : Integrable (E i).wp P := by
    refine ip.mono' ((E i).mb.indicator (E i).mp).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg ((E i).posp x)]
    exact Finset.single_le_sum (f := fun j => (E j).wp x)
      (fun j _ => (E j).posp x) (Finset.mem_univ i)
  have z (i) : Integrable (E i).wm P := by
    refine im.mono' ((E i).mb.indicator (E i).mm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg ((E i).posm x)]
    exact Finset.single_le_sum (f := fun j => (E j).wm x)
      (fun j _ => (E j).posm x) (Finset.mem_univ i)
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    single (E i) v a h (p i) (z i) (os i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← integral_finsetSum _ (f:=fun i x => (E i).wp x * gain d (V x))
      (fun i _ => int_gain v d (p i) (E i).posp),
    ← integral_finsetSum _ (f:=fun i x => (E i).wp x * err V D x)
      (fun i _ => int_err v a h (p i) (E i).posp),
    ← integral_finsetSum _ (f:=fun i x => (E i).wp x * δ) (fun i _ => (p i).mul_const δ),
    ← integral_finsetSum _ (f:=fun i x => (E i).wm x * err V D x)
      (fun i _ => int_err v a h (z i) (E i).posm)] at he
  simp only [← Finset.sum_mul,integral_mul_const] at he
  exact he

private theorem moment (iw : MemLp W 2 P) (hb : lpNorm W 2 P ≤ B) :
    (∫ x, W x ^ 2 ∂P) ≤ B ^ 2 := by
  have hn : √(∫ x, W x ^ 2 ∂P) ≤ B := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      iw.aestronglyMeasurable] at hb
    rw [Real.sqrt_eq_rpow, one_div]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hb
  exact (Real.sqrt_le_iff.mp hn).2

variable [IsProbabilityMeasure P]

private theorem loss (v : Measurable V) (a : Measurable D) (h : ∀ x, |D x| ≤ M) :
    Integrable (fun x => (err V D x)^2) P ∧
      (∫ x, (err V D x)^2 ∂P) ≤ (π/2 + M)^2 := by
  have hle (x) : (err V D x)^2 ≤ (π/2 + M)^2 := by
    have hn : 0 ≤ err V D x := abs_nonneg _
    exact (sq_le_sq₀ hn (hn.trans (err_bd h V x))).mpr (err_bd h V x)
  refine ⟨(integrable_const ((π/2+M)^2)).mono' ((err_meas v a).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x),?_⟩
  have le : (∫ x, (err V D x)^2 ∂P) ≤ ∫ _ : Ω, (π/2+M)^2 ∂P :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _) (ae_of_all _ hle)
  simpa using le

private theorem small (iw : MemLp W 2 P) (hb : lpNorm W 2 P ≤ B)
    (hw : ∀ x, 0 ≤ W x) (v : Measurable V) (a : Measurable D) (h : ∀ x, |D x| ≤ M)
    (hd : 0 < δ) (hr : (∫ x, (err V D x)^2 ∂P) ≤ δ^2) :
    (∫ x, W x * err V D x ∂P) ≤ δ*(B^2+1)/2 := by
  have he := int_err v a h (iw.integrable (by norm_num)) hw
  have h1 := iw.integrable_sq
  have h2 := (loss (P:=P) v a h).1
  have hle : (∫ x, 2*δ*(W x * err V D x) ∂P) ≤
      ∫ x, δ^2*W x^2 + (err V D x)^2 ∂P := by
    refine integral_mono (he.const_mul _) ((h1.const_mul _).add h2) ?_
    intro x
    nlinarith [sq_nonneg (δ*W x - err V D x)]
  rw [integral_const_mul,integral_add (h1.const_mul _) h2,integral_const_mul] at hle
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
  linarith [mul_le_mul_of_nonneg_left (moment iw hb) (sq_nonneg δ)]

def gap (m B c d : ℝ) :=
  let K := 1 + 4*B^2*m/c^2
  c/2 * (arctan (K+d) - arctan K)

def radius (m B c d L : ℝ) := gap m B c d / (2*((L+1)*(B^2+1)))

private theorem radius_pos (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ L) :
    0 < radius m B c d L := by
  have h : 0 < gap m B c d :=
    mul_pos (show 0 < c/2 by positivity) (gain_pos hd (1+4*B^2*m/c^2))
  unfold radius
  positivity

set_option maxHeartbeats 600000 in
private theorem at_scale (E : Fin n → Edit P V d L)
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ L)
    (mv : Measurable V) (pv : ∀ᵐ x ∂P, 0 ≤ V x)
    (iv : Integrable V P) (hm : (∫ x, V x ∂P) ≤ m)
    (ip : MemLp (Wp E) 2 P) (im : MemLp (Wm E) 2 P)
    (bp : lpNorm (Wp E) 2 P ≤ B) (bm : lpNorm (Wm E) 2 P ≤ B)
    (lo : c ≤ ∫ x, Wp E x ∂P)
    (md : Measurable D) (bd : ∀ x, |D x| ≤ M)
    (os : ∀ i, Osc (E i) D (radius m B c d L)) :
    (radius m B c d L)^2 ≤ ∫ x, (err V D x)^2 ∂P := by
  let δ := radius m B c d L
  have hδ : 0 < δ := radius_pos hc hd hl
  have wp := ip.integrable (by norm_num)
  have wm := im.integrable (by norm_num)
  have low : gap m B c d ≤ ∫ x, Wp E x * gain d (V x) ∂P :=
    (gain_from_moments pv (ae_of_all _ (posp E)) iv wp ip.integrable_sq hm hc hd lo
      (moment ip bp)).2
  have up := low.trans (aggregate E mv md bd wp wm os)
  have wt : (∫ x, Wp E x ∂P) ≤ B^2+1 := by
    have le : (∫ x, Wp E x ∂P) ≤ ∫ x, (Wp E x)^2+1 ∂P := by
      refine integral_mono wp (ip.integrable_sq.add (integrable_const _)) ?_
      intro x
      nlinarith [sq_nonneg (Wp E x - 1)]
    rw [integral_add ip.integrable_sq (integrable_const _)] at le
    have he : (∫ _ : Ω, (1:ℝ) ∂P) = 1 := by simp
    rw [he] at le
    linarith [moment ip bp]
  by_contra! hn
  have sp := small ip bp (posp E) mv md bd hδ hn.le
  have sm := small im bm (posm E) mv md bd hδ hn.le
  have e : gap m B c d = δ * (2*((L+1)*(B^2+1))) :=
    ((div_eq_iff (by positivity : 2*((L+1)*(B^2+1)) ≠ 0)).mp (show
      gap m B c d / (2*((L+1)*(B^2+1))) = δ from rfl))
  have upper : gap m B c d ≤ δ*(B^2+1)/2 + (B^2+1)*δ + L*(δ*(B^2+1)/2) :=
    up.trans (add_le_add (add_le_add sp (mul_le_mul_of_nonneg_right wt hδ.le))
      (mul_le_mul_of_nonneg_left sm hl))
  linarith [show 0 < δ*(B^2+1) by positivity,show 0 ≤ L*(δ*(B^2+1)) by positivity]

/-- Use ι the subtype of allowed positive scales, and l the filter induced from
the right-hand limit at zero. The statement also handles any nontrivial filter
of scales. The witness does not depend on D, its bound, or its rate of stability. -/
theorem finite_scale_separation {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : ι → Type*} [∀ h, MeasurableSpace (Ω h)]
    (P : ∀ h, Measure (Ω h)) [∀ h, IsProbabilityMeasure (P h)]
    (V : ∀ h, Ω h → ℝ) (N : ι → ℕ) (E : ∀ h, Fin (N h) → Edit (P h) (V h) d L)
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ L)
    (mv : ∀ h, Measurable (V h)) (pv : ∀ h, ∀ᵐ x ∂P h, 0 ≤ V h x)
    (iv : ∀ h, Integrable (V h) (P h)) (hm : ∀ h, (∫ x, V h x ∂P h) ≤ m)
    (ip : ∀ h, MemLp (Wp (E h)) 2 (P h)) (im : ∀ h, MemLp (Wm (E h)) 2 (P h))
    (bp : ∀ h, lpNorm (Wp (E h)) 2 (P h) ≤ B) (bm : ∀ h, lpNorm (Wm (E h)) 2 (P h) ≤ B)
    (lo : ∀ h, c ≤ ∫ x, Wp (E h) x ∂P h) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ (D : ∀ h, Ω h → ℝ) (M : ℝ),
      (∀ h, Measurable (D h)) → (∀ h x, |D h x| ≤ M) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ h in l, ∀ i, Osc (E h i) (D h) ε) →
      c₄ ≤ liminf (fun h => ∫ x, |arctan (V h x) - D h x|^2 ∂P h) l := by
  have hδ : 0 < radius m B c d L := radius_pos hc hd hl
  refine ⟨(radius m B c d L)^2,by positivity,?_⟩
  intro D M md bd os
  have upper : IsBoundedUnder (· ≤ ·) l (fun h => ∫ x, |arctan (V h x) - D h x|^2 ∂P h) :=
    isBoundedUnder_of ⟨(π/2+M)^2,fun h => (loss (P:=P h) (mv h) (md h) (bd h)).2⟩
  refine le_liminf_of_le upper.isCoboundedUnder_ge ?_
  filter_upwards [os _ hδ] with h hh
  exact at_scale (E h) hc hd hl (mv h) (pv h) (iv h) (hm h) (ip h) (im h)
    (bp h) (bm h) (lo h) (md h) (bd h) hh

end Dot03Separation
#check Dot03Separation.finite_scale_separation
#print axioms Dot03Separation.at_scale
#print axioms Dot03Separation.finite_scale_separation
