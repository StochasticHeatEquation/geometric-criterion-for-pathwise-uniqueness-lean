import Unified.RegularCoupling
import Unified.RegularIterate
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

/-- Absorb the constant before integrating, since the spatial domain is infinite. -/
private theorem absorb_constant {G S K : ℝ × ℝ → ℝ≥0∞} {C e : ℝ≥0∞}
    (hK : Measurable K) (hC : C < ∞)
    (heK : e * (∫⁻ z, K z) ≤ (2:ℝ≥0∞)⁻¹)
    (hg : ∀ᵐ z ∂volume, G z ≤ C + S z + e * conv K G z) :
    ∀ᵐ z ∂volume, G z - 2*C ≤ S z + e * conv K (fun y => G y - 2*C) z := by
  let R := fun y => G y - 2*C
  have h2 : 2*C < ∞ := ENNReal.mul_lt_top (by simp) hC
  filter_upwards [hg] with z hz
  have hm : Measurable (fun p => K (z-p)) := hK.comp (measurable_const.sub measurable_id)
  have hc : conv K G z ≤ (∫⁻ p, K p) * (2*C) + conv K R z := by
    calc
      _ ≤ ∫⁻ p, K (z-p) * (2*C) + K (z-p) * R p := by
        apply lintegral_mono
        intro p
        dsimp only
        rw [← mul_add,add_comm (2*C)]
        exact mul_le_mul_right le_tsub_add _
      _ = _ := by
        rw [lintegral_add_left (show Measurable (fun p => K (z-p) * (2*C)) from
            hm.mul measurable_const),lintegral_mul_const' _ _ h2.ne,lintegral_sub_left_eq_self K z]
        rfl
  have he : e * ((∫⁻ p, K p) * (2*C)) ≤ C := by
    rw [← mul_assoc]
    refine (mul_le_mul_left heK _).trans_eq ?_
    rw [← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
  apply tsub_le_iff_left.mpr
  refine hz.trans ((add_le_add le_rfl (mul_le_mul_right hc _)).trans ?_)
  rw [mul_add e]
  exact (add_le_add le_rfl (add_le_add he le_rfl)).trans_eq (by unfold R; ring)

private theorem absorb_mass {R S K : ℝ × ℝ → ℝ≥0∞} {e : ℝ≥0∞}
    (hK : Measurable K) (hR : Measurable R) (hS : Measurable S)
    (hr : (∫⁻ z, R z) < ∞)
    (heK : e * (∫⁻ z, K z) ≤ (2:ℝ≥0∞)⁻¹)
    (hg : ∀ᵐ z ∂volume, R z ≤ S z + e * conv K R z) :
    (∫⁻ z, R z) ≤ 2 * (∫⁻ z, S z) := by
  have h := lintegral_mono_ae hg
  rw [lintegral_add_left hS,lintegral_const_mul _ (measurable_conv hK hR),
    integral_conv hK hR,← mul_assoc] at h
  let m := ∫⁻ z, R z
  have hhalf : m/2 < ∞ := ENNReal.div_lt_top hr.ne (by simp)
  rw [mul_comm 2,← ENNReal.div_le_iff (by simp) (by simp)]
  apply (ENNReal.add_le_add_iff_right hhalf.ne).mp
  change m/2 + m/2 ≤ (∫⁻ z, S z) + m/2
  rw [ENNReal.add_halves]
  exact h.trans (add_le_add le_rfl ((mul_le_mul_left heK m).trans_eq (by rw [mul_comm]; rfl)))

private abbrev Spacetime := ℝ × ℝ → ℝ≥0∞

private def UniformDom (D : ℝ) (Q : Spacetime → Prop) (J : Spacetime → Spacetime) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ R : Spacetime, Q R →
    ∀ᵐ p ∂volume, δ ≤ p.1 → p.1 ≤ D → R p ≤ B * (1 + J R p)

private theorem uniform_step {D a : ℝ} (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    {Q : Spacetime → Prop} {M : ℝ≥0∞} (hM : M < ∞)
    (hm : ∀ R, Q R → Measurable R ∧ (∫⁻ z, R z) ≤ M)
    (h : UniformDom D Q (conv (kernel a))) {J : Spacetime → Spacetime}
    (hj : UniformDom D Q J) :
    UniformDom D Q (fun R => conv (cut D a) (J R)) := by
  intro δ hδ
  obtain ⟨C,hC,hp⟩ := h δ hδ
  obtain ⟨B,hB,hq⟩ := hj _ (half_pos hδ)
  have ha' := zero_lt_one.trans_le ha
  let E := ENNReal.ofReal (Real.sqrt (δ/2))⁻¹ ^ a
  let A := E * M
  have hA : A < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ha'.le ENNReal.ofReal_ne_top) hM
  let m := ∫⁻ z, cut D a z
  refine ⟨C * (1 + A + B * m + B),ENNReal.mul_lt_top hC ?_,?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hA⟩,ENNReal.mul_lt_top hB
        (cut_finite hD ha ha2)⟩,hB⟩
  intro R hr
  obtain ⟨hmR,hMR⟩ := hm R hr
  filter_upwards [hp R hr] with p hw hx hy
  let x := conv (cut D a) (J R) p
  have hconv : conv (kernel a) R p ≤ A + B * (m + x) :=
    (conv_split ha' hmR hδ hB (hq R hr) hx hy).trans
      (add_le_add (mul_le_mul_right hMR E) le_rfl)
  rw [mul_assoc]
  refine (hw hx hy).trans (mul_le_mul_right ((add_le_add le_rfl hconv).trans ?_) _)
  calc
    _ = 1 + A + B * m + B * x := by ring
    _ ≤ (1 + A + B * m + B) + (1 + A + B * m + B) * x :=
      add_le_add le_self_add (mul_le_mul_left le_add_self _)
    _ = _ := by rw [mul_add,mul_one]

private theorem uniform_strip {D a : ℝ} (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    {Q : Spacetime → Prop} {M : ℝ≥0∞} (hM : M < ∞)
    (hm : ∀ R, Q R → Measurable R ∧ (∫⁻ z, R z) ≤ M)
    (h : UniformDom D Q (conv (kernel a))) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ R, Q R →
      ∀ᵐ p ∂volume, D/2 ≤ p.1 → p.1 ≤ D → R p ≤ A := by
  have h0 : UniformDom D Q id := by
    intro d _
    exact ⟨1,ENNReal.one_lt_top,fun R _ => ae_of_all _ fun _ _ _ => by
      rw [one_mul]; exact le_add_self⟩
  have step {J} := @uniform_step D a hD ha ha2 Q M hM hm h J
  obtain ⟨B,hB,hp⟩ := step (step (step (step h0))) _ (half_pos hD)
  have hK := measurable_cut D a
  have hsq := integral_square_conv hK (cut_four_thirds hD ha ha2)
  refine ⟨B * (1 + (∫⁻ z, conv (cut D a) (cut D a) z ^ 2) * M),
    ENNReal.mul_lt_top hB
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top hsq hM⟩),?_⟩
  intro R hr
  obtain ⟨hmR,hMR⟩ := hm R hr
  filter_upwards [hp R hr] with p hw hx hy
  exact (hw hx hy).trans (mul_le_mul_right (add_le_add le_rfl
    ((conv_four hK hmR p).trans (mul_le_mul_right hMR _))) _)

/-- Uniform convolution absorption. The constant depends only on the fixed
parameters and the forcing envelope. No uniform initial mass bound on G is needed. -/
theorem holder_absorb {D a : ℝ} (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2)
    {C M e : ℝ≥0∞} (hC : C < ∞) (hM : M < ∞) (he : e < ∞)
    (heK : e * (∫⁻ z, cut (D+2) a z) ≤ (2:ℝ≥0∞)⁻¹)
    {b : ℝ → ℝ≥0∞} (hb : ∀ δ : ℝ, 0 < δ → b δ < ∞) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ (G S : ℝ × ℝ → ℝ≥0∞), Measurable G → Measurable S →
      (∫⁻ z, G z) < ∞ → (∫⁻ z, S z) ≤ M →
      (∀ δ : ℝ, 0 < δ → ∀ᵐ z ∂volume, δ ≤ z.1 → z.1 ≤ D → S z ≤ b δ) →
      (∀ᵐ z ∂volume, G z ≤ C + S z + e * conv (cut (D+2) a) G z) →
      ∃ R : ℝ × ℝ → ℝ≥0∞, Measurable R ∧ (∫⁻ z, R z) ≤ A ∧
        (∀ z, G z ≤ A + R z) ∧ ∀ᵐ z ∂volume, D/2 ≤ z.1 → z.1 ≤ D → G z ≤ A := by
  let K := cut (D+2) a
  have hK : Measurable K := measurable_cut _ _
  let Q := fun R : Spacetime => Measurable R ∧ (∫⁻ z, R z) ≤ 2*M ∧
    ∀ δ : ℝ, 0 < δ → ∀ᵐ z ∂volume, δ ≤ z.1 → z.1 ≤ D → R z ≤ b δ + e * conv K R z
  have hd : UniformDom D Q (conv (kernel a)) := by
    intro δ hδ
    refine ⟨b δ + e,ENNReal.add_lt_top.mpr ⟨hb δ hδ,he⟩,?_⟩
    intro R hR
    filter_upwards [hR.2.2 δ hδ] with p hp hx hy
    have hk : conv K R p ≤ conv (kernel a) R p := by
      apply lintegral_mono
      intro z
      apply mul_le_mul_left
      unfold K cut
      split <;> simp
    rw [mul_add,mul_one]
    exact (hp hx hy).trans (add_le_add le_self_add (mul_le_mul' le_add_self hk))
  have h2M : 2*M < ∞ := ENNReal.mul_lt_top (by simp) hM
  obtain ⟨B,hB,hp⟩ := uniform_strip hD ha ha2 h2M (fun R h => ⟨h.1,h.2.1⟩) hd
  have h2C : 2*C < ∞ := ENNReal.mul_lt_top (by simp) hC
  refine ⟨2*C+B+2*M,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h2C,hB⟩,h2M⟩,?_⟩
  intro G S hG hS hg hs hstrip h
  let R := fun z => G z - 2*C
  have hm : Measurable R := hG.sub measurable_const
  have hr : (∫⁻ z, R z) < ∞ :=
    lt_of_le_of_lt (lintegral_mono (fun z => tsub_le_self : R ≤ G)) hg
  have hrg := absorb_constant hK hC heK h
  have hmR : (∫⁻ z, R z) ≤ 2*M :=
    (absorb_mass hK hm hS hr heK hrg).trans (mul_le_mul_right hs _)
  have hQ : Q R := by
    refine ⟨hm,hmR,?_⟩
    intro δ hδ
    filter_upwards [hrg,hstrip δ hδ] with z h1 h2 hl hu
    exact h1.trans (add_le_add (h2 hl hu) le_rfl)
  have hGR (z) : G z ≤ 2*C + R z := tsub_le_iff_left.mp le_rfl
  refine ⟨R,hm,hmR.trans le_add_self,fun z =>
    (hGR z).trans (add_le_add (le_self_add.trans le_self_add) le_rfl),?_⟩
  filter_upwards [hp R hQ] with z hz hl hu
  exact (hGR z).trans ((add_le_add le_rfl (hz hl hu)).trans le_self_add)

end Unified.Regular
