import L10A2.L2Test

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

def Testing (D : Dom) (M : Measure Pt) (T : ℝ≥0) (r : ℝ) (b u : Pt → ℝ) : Prop :=
  ∀ f : Pt → ℝ, BTest f → Integrable f (strip T) →
    act T u f = rhs M T r b u (back D r T f)

theorem finite_tests (ha : ∀ f : Pt → ℝ, BTest f → Integrable f (strip T) →
    Integrable (fun p => u p * f p) (strip T))
    (hb : ∀ f : Pt → ℝ, BTest f → Integrable f (strip T) →
    Integrable (fun p => v p * f p) (strip T)) :
    u =ᵐ[strip T] v ↔
      ∀ f : Pt → ℝ, BTest f → Integrable f (strip T) → act T u f = act T v f := by
  constructor
  · intro h f _ _
    apply integral_congr_ae
    filter_upwards [h] with p hp
    rw [hp]
  intro h
  let χ (s : Set Pt) := s.indicator (fun _ : Pt => (1:ℝ))
  have ht (s : Set Pt) (hs : MeasurableSet s) : BTest (χ s) := by
    refine ⟨measurable_const.indicator hs,1,fun p => ?_⟩
    by_cases hh : p ∈ s <;> simp [χ,hh]
  have hi (s : Set Pt) (hs : MeasurableSet s) (hfin : strip T s < ∞) :
      Integrable (χ s) (strip T) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfin.ne)
  have he (s : Set Pt) (w : Pt → ℝ) :
      (fun p => w p * χ s p) = s.indicator w := by
    funext p
    by_cases hh : p ∈ s <;> simp [χ,hh]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hfin
    have h' := ha (χ s) (ht s hs) (hi s hs hfin)
    rw [he] at h'
    exact (integrable_indicator_iff hs).mp h'
  · intro s hs hfin
    have h' := hb (χ s) (ht s hs) (hi s hs hfin)
    rw [he] at h'
    exact (integrable_indicator_iff hs).mp h'
  intro s hs hfin
  have eq := h (χ s) (ht s hs) (hi s hs hfin)
  unfold act at eq
  rw [he,he,integral_indicator hs,integral_indicator hs] at eq
  exact eq

theorem mild_testing [IsFiniteMeasure M] (hr : 0 ≤ r) (hb : BTest b) (hm : Measurable u)
    (hu : MemLp u 2 (strip T)) :
    Mild D M T r b u ↔ Testing D M T r b u := by
  have wm : Measurable (weight r b u) := hm.mul (weight_bt r hb).1
  have wi := weight_mem r hb hu
  have gi := start_int D hr T M
  let z := fun p => start D r M p + flow D r (strip T) (weight r b u) p
  have eq (f : Pt → ℝ) (hf : BTest f) (hi : Integrable f (strip T)) :
      Integrable (fun p => z p * f p) (strip T) ∧
      act T z f = rhs M T r b u (back D r T f) := by
    obtain ⟨hi',he⟩ := flow_dual_two D hr wm wi hf hi
    constructor
    · simp only [z,add_mul]
      exact (bmul gi hf).add hi'
    have hz : act T z f = act T (start D r M) f +
        act T (flow D r (strip T) (weight r b u)) f := by
      unfold act z
      simp only [add_mul]
      exact integral_add (bmul gi hf) hi'
    rw [hz,he,start_dual D hr T M hf]
    rfl
  change (u =ᵐ[strip T] z) ↔ _
  rw [finite_tests (fun _ => pair_integrable hu) (fun f hf hi => (eq f hf hi).1)]
  exact ⟨fun h f hf hi => (h f hf hi).trans (eq f hf hi).2,
    fun h f hf hi => (h f hf hi).trans (eq f hf hi).2.symm⟩

theorem combo_int (hf : Integrable f (strip T)) (hg : Integrable g (strip T)) (c : ℝ) :
    Integrable (fun p => f p + c * g p) (strip T) :=
  hf.add (hg.const_mul c)

theorem act_combo_two (hu : MemLp u 2 (strip T)) (hf : BTest f) (hg : BTest g)
    (hi : Integrable f (strip T)) (hj : Integrable g (strip T)) (c : ℝ) :
    act T u (fun p => f p + c * g p) = act T u f + c * act T u g := by
  have eq (p : Pt) : u p * (f p + c * g p) = u p * f p + c * (u p * g p) := by ring
  unfold act
  simp_rw [eq]
  rw [integral_add (pair_integrable hu hf hi)
    ((pair_integrable hu hg hj).const_mul c),integral_const_mul]

theorem rhs_shift_two (M : Measure Pt) (r : ℝ) (hb : BTest b)
    (hu : MemLp u 2 (strip T)) (hf : BTest f) (hi : Integrable f (strip T)) :
    rhs M T r b u f = rhs M T 0 b u f + r * act T u f := by
  have eq (p : Pt) : weight r b u p * f p =
      weight 0 b u p * f p + r * (u p * f p) := by unfold weight; ring
  unfold rhs act
  simp_rw [eq]
  rw [integral_add (pair_integrable (weight_mem 0 hb hu) hf hi)
    ((pair_integrable hu hf hi).const_mul r),integral_const_mul]
  ring

theorem testing_iff (h : Single D r T) (hr : 0 ≤ r)
    (hb : BTest b) (hu : MemLp u 2 (strip T)) :
    Testing D M T 0 b u ↔ Testing D M T r b u := by
  constructor
  · intro e f hf hi
    have hg := back_bt D hr T hf
    have hj := back_integrable D hr hf hi
    have he := e _ (comb hf hg (-r)) (combo_int hi hj (-r))
    rw [undamped_test h hr hf,act_combo_two hu hf hg hi hj] at he
    rw [rhs_shift_two M r hb hu hg hj]
    linarith only [he]
  intro e f hf hi
  have hg := back_bt D le_rfl T hf
  have hj := back_integrable D le_rfl hf hi
  have he := e _ (comb hf hg r) (combo_int hi hj r)
  rw [damped_test h hr hf,act_combo_two hu hf hg hi hj,rhs_shift_two M r hb hu hg hj] at he
  linarith only [he]

/-- Full L² equivalence on the unbounded strip, including singular initial
data. No spatial support condition on the potential is needed here. -/
theorem physical_duhamel [IsFiniteMeasure M] (hδ : 0 < δ) (hr : tail a δ * L ≤ r)
    (hb : Measurable b) (hc : Range L b) (hm : Measurable u)
    (hu : MemLp u 2 (Clock.spaceTime T)) :
    Original (physical O) M T a δ b u ↔ Mild (physical O) M T r (potential a δ b) u := by
  obtain ⟨hr',hp,_⟩ := actual_bounds hδ hb hc hr
  change MemLp u 2 (strip T) at hu
  rw [original_iff,negative_iff,mild_testing le_rfl hp hm hu,mild_testing hr' hp hm hu]
  exact testing_iff (physical_single O T hr') hr' hp hu

end Unified.Theory11.BandClosure.A2
end
