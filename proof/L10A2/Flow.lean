import L10A2.Weak

/-! Pathwise L¹ convolution with arbitrary finite Borel inputs and integrable signed densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

def flow (D : Dom) (r : ℝ) (M : Measure Pt) (w : Pt → ℝ) (p : Pt) :=
  ∫ q, w q * k D r q p ∂M

def start (D : Dom) (r : ℝ) (M : Measure Pt) (p : Pt) :=
  ∫ q, k D r q p ∂M

theorem k_total (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (q : Pt) :
    (∫ p, k D r q p ∂strip T) ≤ (times T).real univ := by
  rw [integral_prod _ (k_int D hr T q)]
  refine (integral_mono (k_int D hr T q).integral_prod_left
    (integrable_const (1:ℝ)) (fun t => k_mass D hr t q)).trans_eq ?_
  simp [integral_const]

theorem flow_prod [SFinite M] (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0)
    (hm : Measurable u) (hu : Integrable u M) :
    Integrable (fun z : Pt × Pt => u z.1 * k D r z.1 z.2) (M.prod (strip T)) := by
  have m : Measurable (fun z : Pt × Pt => u z.1 * k D r z.1 z.2) :=
    (hm.comp measurable_fst).mul (k_meas D r)
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun q => (k_int D hr T q).const_mul (u q)),?_⟩
  refine (hu.norm.mul_const ((times T).real univ)).mono'
    (m.norm.stronglyMeasurable.integral_prod_right' (ν := strip T)).aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul,Real.norm_of_nonneg (k_nn _ _ _ _),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (k_total D hr T q) (norm_nonneg _)

theorem flow_int [SFinite M] (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0)
    (hm : Measurable u) (hu : Integrable u M) :
    Integrable (flow D r M u) (strip T) :=
  (flow_prod D hr T hm hu).integral_prod_right

theorem start_flow (D : Dom) (r : ℝ) (M : Measure Pt) :
    start D r M = flow D r M (fun _ => 1) := by
  funext p
  simp [start,flow]

theorem start_int (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (M : Measure Pt) [IsFiniteMeasure M] :
    Integrable (start D r M) (strip T) := by
  rw [start_flow]
  exact flow_int D hr T measurable_const (integrable_const _)

theorem flow_dual [SFinite M] (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0)
    (hm : Measurable u) (hu : Integrable u M) (hf : BTest f) :
    act T (flow D r M u) f = ∫ q, u q * back D r T f q ∂M := by
  obtain ⟨B,hB⟩ := hf.2
  have hi := (flow_prod D hr T hm hu).mul_bdd (c := B)
    (hf.1.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hB z.2)
  unfold act flow
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap (f := fun q p => u q * k D r q p * f p) hi]
  apply integral_congr_ae
  filter_upwards with q
  simp only [back,mul_assoc,integral_const_mul]

theorem start_dual (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (M : Measure Pt)
    [IsFiniteMeasure M] (hf : BTest f) :
    act T (start D r M) f = ∫ q, back D r T f q ∂M := by
  rw [start_flow,flow_dual D hr T measurable_const (integrable_const _) hf]
  simp

theorem equal_tests (hu : Integrable u (strip T)) (hv : Integrable v (strip T)) :
    u =ᵐ[strip T] v ↔ ∀ f : Pt → ℝ, BTest f → act T u f = act T v f := by
  constructor
  · intro h f _
    apply integral_congr_ae
    filter_upwards [h] with p hp
    rw [hp]
  intro h
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ _ => hu.integrableOn
  · exact fun _ _ _ => hv.integrableOn
  intro s hs _
  let χ := s.indicator (fun _ : Pt => (1:ℝ))
  have ht : BTest χ := by
    refine ⟨measurable_const.indicator hs,1,fun p => ?_⟩
    by_cases h : p ∈ s <;> simp [χ,h]
  have he (w : Pt → ℝ) : act T w χ = ∫ p in s, w p ∂strip T := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : p ∈ s <;> simp [χ,h]
  rw [← he,← he]
  exact h χ ht

def Mild (D : Dom) (M : Measure Pt) (T : ℝ≥0) (r : ℝ) (b u : Pt → ℝ) : Prop :=
  u =ᵐ[strip T] fun p => start D r M p + flow D r (strip T) (weight r b u) p

def Negative (D : Dom) (M : Measure Pt) (T : ℝ≥0) (b u : Pt → ℝ) : Prop :=
  u =ᵐ[strip T] fun p => start D 0 M p - flow D 0 (strip T) (fun q => b q * u q) p

theorem negative_iff : Negative D M T b u ↔ Mild D M T 0 b u := by
  have he (p : Pt) : flow D 0 (strip T) (weight 0 b u) p =
      -flow D 0 (strip T) (fun q => b q * u q) p := by
    unfold flow
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with q
    unfold weight
    ring
  simp only [Negative,Mild,he,sub_eq_add_neg]

theorem mild_weak [IsFiniteMeasure M] (hr : 0 ≤ r) (hb : BTest b)
    (hm : Measurable u) (hu : Integrable u (strip T)) :
    Mild D M T r b u ↔ Weak D M T r b u := by
  have wm : Measurable (weight r b u) := hm.mul (weight_bt r hb).1
  have wi := weight_int r hb hu
  have gi := start_int D hr T M
  have fi := flow_int D hr T wm wi
  have eq (f : Pt → ℝ) (hf : BTest f) :
      act T (fun p => start D r M p + flow D r (strip T) (weight r b u) p) f =
        rhs M T r b u (back D r T f) := by
    have h : act T (fun p => start D r M p + flow D r (strip T) (weight r b u) p) f =
        act T (start D r M) f + act T (flow D r (strip T) (weight r b u)) f := by
      unfold act
      simp only [add_mul]
      exact integral_add (bmul gi hf) (bmul fi hf)
    rw [h,start_dual D hr T M hf,flow_dual D hr T wm wi hf]
    rfl
  have hi : Integrable (fun p => start D r M p + flow D r (strip T) (weight r b u) p)
      (strip T) := gi.add fi
  unfold Mild Weak
  rw [equal_tests hu hi]
  exact ⟨fun h f hf => (h f hf).trans (eq f hf),
    fun h f hf => (h f hf).trans (eq f hf).symm⟩

theorem duhamel [IsFiniteMeasure M] (a : Single D r T) (hr : 0 ≤ r)
    (hb : BTest b) (hm : Measurable u) (hu : Integrable u (strip T)) :
    Negative D M T b u ↔ Mild D M T r b u := by
  rw [negative_iff,mild_weak le_rfl hb hm hu,mild_weak hr hb hm hu]
  exact weak_iff a hr hb hu

/-- One only needs the original product in L¹ to obtain the missing
strip integrability on the negative-potential side. -/
theorem negative_int [IsFiniteMeasure M] (h : Negative D M T b u)
    (hm : Measurable (fun p => b p * u p)) (hi : Integrable (fun p => b p * u p) (strip T)) :
    Integrable u (strip T) :=
  ((start_int D le_rfl T M).sub (flow_int D le_rfl T hm hi)).congr h.symm

end Unified.Theory11.BandClosure.A2
end
