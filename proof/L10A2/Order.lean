import L10A2.Flow

/-! The negative part tests first a single path, then the actual difference on nested domains. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

def Range (r : ℝ) (b : Pt → ℝ) : Prop := ∀ p, 0 ≤ b p ∧ b p ≤ r

theorem positive_aux (D : Dom) (hr : 0 ≤ r) (hb : BTest b) (hc : Range r b)
    (hm : Measurable u) (hu : Integrable u (strip T))
    (h : ∀ f : Pt → ℝ, BTest f → (∀ p, 0 ≤ f p) →
      act T (weight r b u) (back D r T f) ≤ act T u f) :
    ∀ᵐ p ∂strip T, 0 ≤ u p := by
  let s := {p | u p < 0}
  let χ := s.indicator (fun _ : Pt => (1:ℝ))
  have hs : MeasurableSet s := measurableSet_lt hm measurable_const
  have hχ (p : Pt) : 0 ≤ χ p ∧ ‖χ p‖ ≤ 1 := by
    by_cases hx : p ∈ s <;> simp [χ,hx]
  have ht : BTest χ := ⟨measurable_const.indicator hs,1,fun p => (hχ p).2⟩
  have hi := bmul hu ht
  have hw := bmul (weight_int r hb hu) (back_bt D hr T ht)
  have he : rate r T * act T u χ ≤ act T (weight r b u) (back D r T χ) := by
    unfold act
    rw [← integral_const_mul]
    apply integral_mono (hi.const_mul _) hw
    intro p
    have hm' := back_nn D r T (fun p => (hχ p).1) p
    have hr' := contract D hr T p (fun p => (hχ p).2)
    rw [Real.norm_of_nonneg hm',mul_one] at hr'
    have hle : (r - b p) * back D r T χ p ≤ rate r T :=
      (mul_le_mul_of_nonneg_right (sub_le_self _ (hc p).1) hm').trans hr'
    by_cases hp : p ∈ s
    · have hp' : u p < 0 := hp
      have he' := mul_le_mul_of_nonpos_left hle hp'.le
      simp only [χ,indicator_of_mem hp,mul_one,weight]
      exact (mul_comm _ _).trans_le (he'.trans_eq (mul_assoc _ _ _).symm)
    have hp' : 0 ≤ u p := le_of_not_gt hp
    dsimp only
    rw [show χ p = 0 from indicator_of_notMem hp _,mul_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hp' (sub_nonneg.mpr (hc p).2)) hm'
  have hv := he.trans (h _ ht (fun p => (hχ p).1))
  have hpos : 0 ≤ act T u χ := by
    by_contra! hn
    exact (mul_lt_mul_of_neg_right (rate_lt r T) hn).not_ge (by simpa using hv)
  have hn (p : Pt) : 0 ≤ -(u p * χ p) := by
    by_cases hp : p ∈ s
    · have hp' : u p < 0 := hp
      simp [χ,hp,hp'.le]
    simp [χ,hp]
  have hz : (∫ p, -(u p * χ p) ∂strip T) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    rw [integral_neg]
    exact neg_nonpos.mpr hpos
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi.neg).mp hz
  filter_upwards [hzero] with p hp
  by_contra! hn'
  have hmem : p ∈ s := hn'
  have he' : -(u p * χ p) = 0 := hp
  simp [χ,hmem,hn'.ne] at he'

theorem positive [IsFiniteMeasure M] (hr : 0 ≤ r) (hb : BTest b) (hc : Range r b)
    (hm : Measurable u) (hu : Integrable u (strip T)) (h : Weak D M T r b u) :
    ∀ᵐ p ∂strip T, 0 ≤ u p := by
  apply positive_aux D hr hb hc hm hu
  intro f hf hn
  rw [h f hf,rhs]
  exact le_add_of_nonneg_left (integral_nonneg (back_nn D r T hn))

theorem rhs_nn (M : Measure Pt) (hc : Range r b)
    (hu : ∀ᵐ p ∂strip T, 0 ≤ u p) (hf : ∀ q, 0 ≤ f q) :
    0 ≤ rhs M T r b u f := by
  apply add_nonneg (integral_nonneg hf)
  apply integral_nonneg_of_ae
  filter_upwards [hu] with p hp
  exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr (hc p).2)) (hf _)

theorem rhs_mono [IsFiniteMeasure M] [IsFiniteMeasure N] (hMN : M ≤ N)
    (hb : BTest b) (hc : Range r b) (hu : Integrable u (strip T))
    (hv : Integrable v (strip T)) (h₁ : ∀ᵐ p ∂strip T, 0 ≤ u p)
    (h₂ : ∀ᵐ p ∂strip T, u p ≤ v p) (hf : BTest f) (hg : BTest g)
    (hn : ∀ q, 0 ≤ f q) (hle : ∀ q, f q ≤ g q) :
    rhs M T r b u f ≤ rhs N T r b v g := by
  apply add_le_add
  · exact (integral_mono_measure hMN (ae_of_all _ hn) (bint hf)).trans
      (integral_mono (bint hf) (bint hg) hle)
  apply integral_mono_ae (bmul (weight_int r hb hu) hf) (bmul (weight_int r hb hv) hg)
  filter_upwards [h₁,h₂] with p hp hp'
  have hz := sub_nonneg.mpr (hc p).2
  exact mul_le_mul (mul_le_mul_of_nonneg_right hp' hz) (hle p) (hn p)
    (mul_nonneg (hp.trans hp') hz)

theorem difference_act (hu : Integrable u (strip T)) (hv : Integrable v (strip T)) (hf : BTest f) :
    act T (v-u) f = act T v f - act T u f := by
  unfold act
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (bmul hv hf) (bmul hu hf)

theorem ordered [IsFiniteMeasure M] [IsFiniteMeasure N] (hr : 0 ≤ r) (hb : BTest b)
    (hc : Range r b) (hDE : nested D E) (hMN : M ≤ N)
    (hm : Measurable u) (hn : Measurable v) (hu : Integrable u (strip T))
    (hv : Integrable v (strip T)) (h : Weak D M T r b u) (h' : Weak E N T r b v) :
    ∀ᵐ p ∂strip T, 0 ≤ u p ∧ u p ≤ v p := by
  have hp := positive hr hb hc hm hu h
  have hd : ∀ᵐ p ∂strip T, 0 ≤ (v-u) p := by
    apply positive_aux E hr hb hc (hn.sub hm) (hv.sub hu)
    intro f hf hf'
    have he := rhs_mono hMN hb hc hu hu hp (ae_of_all _ (fun _ => le_rfl))
      (back_bt D hr T hf) (back_bt E hr T hf) (back_nn D r T hf')
      (back_le hDE hr T hf hf')
    have hz : weight r b (v-u) = weight r b v - weight r b u := by
      funext p
      simp only [weight,Pi.sub_apply,sub_mul]
    rw [difference_act hu hv hf,h f hf,h' f hf,hz,
      difference_act (weight_int r hb hu) (weight_int r hb hv) (back_bt E hr T hf)]
    unfold rhs at he ⊢
    linarith only [he]
  filter_upwards [hp,hd] with p hp' hd'
  exact ⟨hp',sub_nonneg.mp hd'⟩

def diagonal (D : Dom) (M : Measure Pt) (S : ℝ≥0) (φ : ℝ → ℝ) :=
  ∫ q, (Prod.fst ⁻¹' {(S:ℝ)} ∩ Prod.snd ⁻¹' (area D).V).indicator
    (fun p : Pt => φ p.2) q ∂M

def read (D : Dom) (M : Measure Pt) (T S : ℝ≥0) (b u : Pt → ℝ) (φ : ℝ → ℝ) :=
  observed D M T S 0 b u φ + diagonal D M S φ

theorem diagonal_order [IsFiniteMeasure M] [IsFiniteMeasure N] (hDE : nested D E)
    (hMN : M ≤ N) (S : ℝ≥0) (hf : BTest φ) (hn : ∀ y, 0 ≤ φ y) :
    0 ≤ diagonal D M S φ ∧ diagonal D M S φ ≤ diagonal E N S φ := by
  let s (A : Dom) : Set Pt := Prod.fst ⁻¹' {(S:ℝ)} ∩ Prod.snd ⁻¹' (area A).V
  let x (p : Pt) := φ p.2
  have ms (A : Dom) : MeasurableSet (s A) := (measurable_fst (measurableSet_singleton _)).inter
    (measurable_snd (area A).opened.measurableSet)
  have hle : s D ⊆ s E := fun _ h => ⟨h.1,hDE h.2⟩
  have hp (A : Dom) (p : Pt) : 0 ≤ (s A).indicator x p :=
    Set.indicator_nonneg (fun _ _ => hn _) _
  have hb : BTest x := by
    obtain ⟨hm,B,hB⟩ := hf
    exact ⟨hm.comp measurable_snd,B,fun p => hB p.2⟩
  have hi : Integrable x N := bint hb
  refine ⟨integral_nonneg (hp D),(integral_mono_measure hMN (ae_of_all _ (hp D))
    (hi.indicator (ms D))).trans (integral_mono (hi.indicator (ms D))
      (hi.indicator (ms E)) ?_)⟩
  intro p
  by_cases h : p ∈ s D
  · rw [indicator_of_mem h,indicator_of_mem (hle h)]
  rw [indicator_of_notMem h]
  exact hp E p

theorem read_order [IsFiniteMeasure M] [IsFiniteMeasure N] (a : Single D r T)
    (a' : Single E r T) (hr : 0 ≤ r) (hb : BTest b) (hc : Range r b)
    (hDE : nested D E) (hMN : M ≤ N) (hu : Integrable u (strip T))
    (hv : Integrable v (strip T)) (h : Weak D M T 0 b u) (h' : Weak E N T 0 b v)
    (hp : ∀ᵐ p ∂strip T, 0 ≤ u p ∧ u p ≤ v p)
    {S : ℝ≥0} (hS : S ≤ T) (hf : BTest φ) (hn : ∀ y, 0 ≤ φ y) :
    0 ≤ read D M T S b u φ ∧ read D M T S b u φ ≤ read E N T S b v φ := by
  have hz := hp.mono (fun _ h => h.1)
  have he := diagonal_order hDE hMN S hf hn
  unfold read
  rw [observed_eq a hr hb hu h hS hf,observed_eq a' hr hb hv h' hS hf]
  exact ⟨add_nonneg (rhs_nn M hc hz (test_nn D r S hn)) he.1,
    add_le_add (rhs_mono hMN hb hc hu hv hz (hp.mono (fun _ h => h.2))
      (test_bt D hr S hf) (test_bt E hr S hf) (test_nn D r S hn)
        (test_le hDE r S hf hn)) he.2⟩

end Unified.Theory11.BandClosure.A2
end
