import Unified.RegularIterateKernel

/-! Interior boundedness from a spacetime convolution inequality.
On each iteration the earlier times are handled using only the total mass.
The fourth convolution maps L¹ to L∞ by repeated Cauchy-Schwarz. -/

open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

variable {D a δ : ℝ} {F G : ℝ × ℝ → ℝ≥0∞}

/-- No support condition on the input is needed. Times before δ/2 have
uniformly positive lag. Times after D have zero kernel. -/
theorem conv_split (ha : 0 < a) (hm : Measurable F) (hδ : 0 < δ)
    {B : ℝ≥0∞} (hb : B < ∞)
    (hg : ∀ᵐ z ∂volume, δ/2 ≤ z.1 → z.1 ≤ D → F z ≤ B * (1 + G z))
    {p : ℝ × ℝ} (hp : δ ≤ p.1) (hp' : p.1 ≤ D) :
    conv (kernel a) F p ≤
      ENNReal.ofReal (Real.sqrt (δ/2))⁻¹ ^ a * (∫⁻ z, F z) +
      B * ((∫⁻ z, cut D a z) + conv (cut D a) G p) := by
  let E := ENNReal.ofReal (Real.sqrt (δ/2))⁻¹ ^ a
  let k (z : ℝ × ℝ) := cut D a (p-z)
  have hk : Measurable k := (measurable_cut D a).comp (measurable_const.sub measurable_id)
  have hu : (∫⁻ z, E * F z + B * (k z + k z * G z)) =
      E * (∫⁻ z, F z) + B * ((∫⁻ z, cut D a z) + conv (cut D a) G p) := by
    rw [lintegral_add_left (show Measurable (fun z => E * F z) from measurable_const.mul hm), lintegral_const_mul _ hm,
      lintegral_const_mul' _ _ hb.ne,lintegral_add_left hk]
    rw [show (∫⁻ z, k z) = ∫⁻ z, cut D a z from lintegral_sub_left_eq_self _ p]
    rfl
  refine le_trans (lintegral_mono_ae ?_) hu.le
  filter_upwards [hg] with z hz
  rcases lt_or_ge z.1 (δ/2) with he|he
  · refine le_add_right (mul_le_mul_left (kernel_le (half_pos hδ) ha.le ?_) _)
    simp only [Prod.fst_sub]
    linarith
  rcases le_or_gt z.1 D with hD|hD
  · have ht : (p-z).1 ≤ D := by simp only [Prod.fst_sub]; linarith
    have hke : kernel a (p-z) = k z := (cut_eq ht).symm
    rw [hke]
    refine le_add_left ((mul_le_mul_right (hz he hD) _).trans_eq ?_)
    ring
  · rw [kernel_zero ha (show (p-z).1 ≤ 0 from sub_nonpos.mpr (hp'.trans hD.le)),zero_mul]
    exact zero_le

private def Dominated (D : ℝ) (F G : ℝ × ℝ → ℝ≥0∞) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℝ≥0∞, B < ∞ ∧
    ∀ᵐ p ∂volume, δ ≤ p.1 → p.1 ≤ D → F p ≤ B * (1 + G p)

private theorem inflate (A B C x : ℝ≥0∞) :
    1 + (A + B * (C + x)) ≤ (1 + A + B * C + B) * (1 + x) := by
  calc
    _ = 1 + A + B * C + B * x := by ring
    _ ≤ (1 + A + B * C + B) + (1 + A + B * C + B) * x :=
      add_le_add le_self_add (mul_le_mul_left le_add_self _)
    _ = _ := by rw [mul_add,mul_one]

private theorem improve (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hm : Measurable F) (hf : (∫⁻ z, F z) < ∞)
    (h : Dominated D F (conv (kernel a) F)) (hg : Dominated D F G) :
    Dominated D F (conv (cut D a) G) := by
  intro δ hδ
  obtain ⟨C,hC,hp⟩ := h δ hδ
  obtain ⟨B,hB,hq⟩ := hg _ (half_pos hδ)
  have ha' := zero_lt_one.trans_le ha
  let A := ENNReal.ofReal (Real.sqrt (δ/2))⁻¹ ^ a * (∫⁻ z, F z)
  have hA : A < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ha'.le ENNReal.ofReal_ne_top) hf
  refine ⟨C * (1 + A + B * (∫⁻ z, cut D a z) + B),ENNReal.mul_lt_top hC ?_,?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hA⟩,ENNReal.mul_lt_top hB
        (cut_finite hD ha ha2)⟩,hB⟩
  filter_upwards [hp] with p hw hx hy
  rw [mul_assoc]
  exact (hw hx hy).trans (mul_le_mul_right
    ((add_le_add le_rfl (conv_split ha' hm hδ hB hq hx hy)).trans (inflate ..)) _)

/-- An L¹ input satisfying the Volterra inequality on every positive-time
strip is essentially bounded on each such strip, uniformly over all space.
Neither the strip constants nor the exceptional sets need to be shared. -/
theorem strip_bound (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hm : Measurable F) (hf : (∫⁻ z, F z) < ∞)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᵐ p ∂volume, δ ≤ p.1 → p.1 ≤ D → F p ≤ C * (1 + conv (kernel a) F p))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ᵐ p ∂volume, δ ≤ p.1 → p.1 ≤ D → F p ≤ A := by
  have h0 : Dominated D F F := by
    intro d _
    exact ⟨1,ENNReal.one_lt_top,ae_of_all _ fun _ _ _ => by rw [one_mul];exact le_add_self⟩
  have step {G} := @improve D a F G hD ha ha2 hm hf h
  obtain ⟨B,hB,hp⟩ := step (step (step (step h0))) δ hδ
  have hK := measurable_cut D a
  have hsq := integral_square_conv hK (cut_four_thirds hD ha ha2)
  refine ⟨B * (1 + (∫⁻ z, conv (cut D a) (cut D a) z ^ 2) * (∫⁻ z, F z)),
    ENNReal.mul_lt_top hB
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top hsq hf⟩),?_⟩
  filter_upwards [hp] with p hw hx hy
  exact (hw hx hy).trans (mul_le_mul_right (add_le_add le_rfl (conv_four hK hm p)) _)

/-- A strip bound on the input outside a null set gives a pointwise bound
on the convolution. The exceptional set does not restrict output times. -/
theorem conv_strip_bound (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    (hm : Measurable F) (hf : (∫⁻ z, F z) < ∞)
    (δ : ℝ) (hδ : 0 < δ) {A : ℝ≥0∞} (hA : A < ∞)
    (h : ∀ᵐ p ∂volume, δ/2 ≤ p.1 → p.1 ≤ D → F p ≤ A) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ p : ℝ × ℝ, δ ≤ p.1 → p.1 ≤ D → conv (kernel a) F p ≤ B := by
  have hp := zero_lt_one.trans_le ha
  refine ⟨ENNReal.ofReal (Real.sqrt (δ/2))⁻¹ ^ a * (∫⁻ z, F z) +
    A * (∫⁻ z, cut D a z),ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hf,
        ENNReal.mul_lt_top hA (cut_finite hD ha ha2)⟩,?_⟩
  intro p hl hu
  have hh := conv_split (G:=0) hp hm hδ hA (by simpa using h) hl hu
  simpa only [conv_eq,lconvolution_zero,zero_lconvolution,Pi.zero_apply,add_zero] using hh

end Unified.Regular
#print axioms Unified.Regular.conv_split
#print axioms Unified.Regular.strip_bound
#print axioms Unified.Regular.conv_strip_bound
