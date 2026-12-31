import Unified.HolderMoments

/-! Vertical integrals turn spacetime convolution into spatial convolution.
The contraction applies after subtracting a spatially constant bound. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular.Envelope

def line (F : ℝ × ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ t, F (t,x)

variable {K F : ℝ × ℝ → ℝ≥0∞}

lemma line_meas (hF : Measurable F) : Measurable (line F) := hF.lintegral_prod_left'

lemma line_int (hF : Measurable F) : (∫⁻ x, line F x) = ∫⁻ p, F p := by
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ hF.aemeasurable]
  rfl

lemma line_ae {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ x ∂volume, ∀ᵐ t ∂volume, p (t,x) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

def avg (k f : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ y, k (x-y) * f y

theorem line_conv (hk : Measurable K) (hf : Measurable F) (x : ℝ) :
    line (conv K F) x = avg (line K) (line F) x := by
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => K ((p.1,x)-p.2) * F p.2) :=
    (hk.comp ((measurable_fst.prodMk measurable_const).sub measurable_snd)).mul
      (hf.comp measurable_snd)
  unfold line conv avg
  rw [lintegral_lintegral_swap hm.aemeasurable,Measure.volume_eq_prod]
  have hm' : Measurable (fun z : ℝ × ℝ => ∫⁻ t, K ((t,x)-z) * F z) := hm.lintegral_prod_left'
  rw [lintegral_prod_symm _ hm'.aemeasurable]
  apply lintegral_congr
  intro y
  have hy : Measurable (fun s => F (s,y)) := hf.comp measurable_prodMk_right
  rw [← lintegral_const_mul _ hy]
  apply lintegral_congr
  intro s
  have ht : Measurable (fun t => K ((t,x)-(s,y))) :=
    hk.comp ((measurable_id.prodMk measurable_const).sub measurable_const)
  rw [lintegral_mul_const _ ht]
  exact congrArg (· * F (s,y)) (lintegral_sub_right_eq_self (fun t => K (t,x-y)) s)

variable {k f : ℝ → ℝ≥0∞}

lemma avg_int (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ x, avg k f x) = (∫⁻ x, k x) * (∫⁻ x, f x) := by
  unfold avg
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_const_mul _ hf]
    apply lintegral_congr
    intro y
    rw [lintegral_mul_const _ (show Measurable (fun x => k (x-y)) from
      hk.comp (measurable_id.sub measurable_const)),lintegral_sub_right_eq_self]
  exact ((hk.comp (measurable_fst.sub measurable_snd)).mul
    (hf.comp measurable_snd)).aemeasurable

lemma avg_le {A : ℝ≥0∞} (hA : A < ∞)
    (h : ∀ᵐ y ∂volume, f y ≤ A) (x : ℝ) :
    avg k f x ≤ (∫⁻ z, k z) * A := by
  refine (lintegral_mono_ae (g:=fun y => k (x-y)*A) ?_).trans_eq ?_
  · filter_upwards [h] with y hy using mul_le_mul_right hy _
  rw [lintegral_mul_const' _ _ hA.ne,lintegral_sub_left_eq_self]

/-- Absorb after integrating in time. The positive excess has finite spatial mass
even though the constant comparison function does not. -/
theorem avg_absorb (hk : Measurable k) (hf : Measurable f) (hf' : (∫⁻ x, f x) < ∞)
    {A e : ℝ≥0∞} (hA : A < ∞) (he : e < ∞)
    (hsmall : e * (∫⁻ x, k x) ≤ (2:ℝ≥0∞)⁻¹)
    (h : ∀ᵐ x ∂volume, f x ≤ A + e * avg k f x) :
    ∀ᵐ x ∂volume, f x ≤ 2*A := by
  let R := fun x => f x - 2*A
  have hr : Measurable R := hf.sub measurable_const
  have h2 : 2*A < ∞ := ENNReal.mul_lt_top (by simp) hA
  have hd : ∀ᵐ x ∂volume, R x ≤ e * avg k R x := by
    filter_upwards [h] with x hx
    have hm : Measurable (fun y => k (x-y)) := hk.comp (measurable_const.sub measurable_id)
    have hc : avg k f x ≤ (∫⁻ p, k p) * (2*A) + avg k R x := by
      calc
        _ ≤ ∫⁻ y, k (x-y) * (2*A) + k (x-y) * R y := by
          apply lintegral_mono
          intro y
          dsimp only
          rw [← mul_add,add_comm (2*A)]
          exact mul_le_mul_right le_tsub_add _
        _ = _ := by
          rw [lintegral_add_left (show Measurable (fun p => k (x-p) * (2*A)) from
              hm.mul measurable_const),lintegral_mul_const' _ _ h2.ne,lintegral_sub_left_eq_self k x]
          rfl
    have hb : e * ((∫⁻ p, k p) * (2*A)) ≤ A := by
      rw [← mul_assoc]
      refine (mul_le_mul_left hsmall _).trans_eq ?_
      rw [← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
    apply tsub_le_iff_left.mpr
    refine hx.trans ((add_le_add le_rfl (mul_le_mul_right hc _)).trans ?_)
    rw [mul_add e,← add_assoc]
    conv_rhs => rw [two_mul]
    exact add_le_add (add_le_add le_rfl hb) le_rfl
  let m := ∫⁻ x, R x
  have hm : m < ∞ := lt_of_le_of_lt (lintegral_mono (fun _ => tsub_le_self : R ≤ f)) hf'
  have hmass := lintegral_mono_ae hd
  rw [lintegral_const_mul' _ _ he.ne,avg_int hk hr,← mul_assoc] at hmass
  have hh : m ≤ m/2 := hmass.trans ((mul_le_mul_left hsmall m).trans_eq (by rw [mul_comm]; rfl))
  have hzero : m/2 ≤ 0 := by
    apply (ENNReal.add_le_add_iff_right (ENNReal.div_lt_top hm.ne (by simp : (2:ℝ≥0∞) ≠ 0)).ne).mp
    rw [zero_add,ENNReal.add_halves]
    exact hh
  have heq : R =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff hr).mp ((hh.trans hzero).antisymm zero_le)
  filter_upwards [heq] with x hx
  exact tsub_eq_zero_iff_le.mp hx

end Unified.Regular.Envelope
#print axioms Unified.Regular.Envelope.avg_absorb
#print axioms Unified.Regular.Envelope.line_conv
