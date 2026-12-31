import Unified.LinearUnique16.Fields
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v f g : ScalarField Ω} {L C η : ℝ} {A : Heat}
    {σ ρ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}

lemma unit_vector : ∃ x : Space, ‖x‖ = 1 := by
  let E := Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1
  have he : (volume : Measure Plane) E = 1 := by
    simp [E,Measure.volume_eq_prod ℝ ℝ,Real.volume_Ioc]
  have hm : MeasurableSet E := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : (volume : Measure Plane) E ≠ ∞ := by rw [he]; simp
  refine ⟨indicatorConstLp 2 hm hf (1:ℝ),?_⟩
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,measureReal_def,he]
  simp

def embed (x : Space) (f : ScalarField Ω) : Input Ω :=
  fun s ω y => f s ω y • x

lemma embed_l2 {x : Space} (hx : ‖x‖ = 1) (h : FieldL2 P F T f) :
    InputL2 P F T (embed x f) := by
  have hp : Tail.Pred F (embed x f) := h.pred.smul measurable_const
  refine ⟨hp,?_⟩
  filter_upwards [h.mem] with ω hw
  refine hw.mono (slice_meas hp ω).aestronglyMeasurable ?_
  filter_upwards with p
  simp [slice,embed,norm_smul,hx]

lemma coord_embed {x : Space} (hx : ‖x‖ = 1) (f : ScalarField Ω) :
    coord x (embed x f) = f := by
  funext s ω y
  simp [coord,embed,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]

theorem scalar_sub (B : Integral P F T) (hf : FieldL2 P F T f) (hg : FieldL2 P F T g) :
    ∀ᵐ ω ∂P, B.scalar (f-g) T ω = B.scalar f T ω - B.scalar g T ω := by
  obtain ⟨x,hx⟩ := unit_vector
  have he : embed x (f-g) = embed x f - embed x g := by
    funext s ω y
    simp only [embed,Pi.sub_apply,sub_smul]
  have hd := B.test _ (embed_l2 hx (hf.sub hg)) x
  have hu := B.test _ (embed_l2 hx hf) x
  have hv := B.test _ (embed_l2 hx hg) x
  rw [coord_embed hx,he] at hd
  rw [coord_embed hx] at hu hv
  filter_upwards [hd,hu,hv,B.sub _ _ (embed_l2 hx hf) (embed_l2 hx hg)] with ω h1 h2 h3 h4
  rw [← h1,h4,inner_sub_right,h2,h3]

theorem scalar_congr (B : Integral P F T) (ha : ScalarAdapted B)
    (hf : FieldL2 P F T f) (hg : FieldL2 P F T g)
    (he : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime T] slice g ω) :
    B.scalar f T =ᵐ[P] B.scalar g T := by
  have hz : (∫⁻ ω, ∫⁻ p, ‖slice (f-g) ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) = 0 := by
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (lintegral_zero)
    filter_upwards [he] with ω hw
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (lintegral_zero)
    filter_upwards [hw] with p hp
    change ‖slice f ω p - slice g ω p‖ₑ ^ 2 = 0
    simp [hp]
  have hv := B.scalar_variance _ (hf.sub hg) (by rw [hz]; simp)
  rw [hz,mul_zero,nonpos_iff_eq_zero] at hv
  have hm : Measurable (B.scalar (f-g) T) := (ha _ (hf.sub hg) T le_rfl).mono (F.le _) le_rfl
  have he' := (lintegral_eq_zero_iff (hm.eNorm.pow_const (2:ℕ))).mp hv
  filter_upwards [he',scalar_sub B hf hg] with ω h0 hd
  change ‖B.scalar (f-g) T ω‖ₑ ^ 2 = 0 at h0
  simpa [hd,sub_eq_zero] using h0

lemma stop_l2 (h : FieldL2 P F T f) (hs : IsStoppingTime F (liftTime σ)) :
    FieldL2 P F T (stopField (liftTime σ) f) := by
  have hp := h.pred.stopField hs
  refine ⟨hp,?_⟩
  filter_upwards [h.mem] with ω hw
  refine hw.mono (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [slice,stopField]
  split <;> simp

theorem scalar_before (B : Integral P F T) (ha : ScalarAdapted B)
    (hf : FieldL2 P F T f) (hg : FieldL2 P F T g)
    (hs : IsStoppingTime F (liftTime σ)) (ht : t ≤ T)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      p.1.toNNReal ≤ σ ω → slice f ω p = slice g ω p) :
    ∀ᵐ ω ∂P, t ≤ σ ω → B.scalar f t ω = B.scalar g t ω := by
  let ρ := fun ω => min (σ ω) t
  have hr : IsStoppingTime F (liftTime ρ) := by
    have hx : liftTime ρ = fun ω => min (liftTime σ ω) (t : WithTop ℝ≥0) := by
      funext ω
      simp [liftTime,ρ]
    rw [hx]
    exact hs.min (isStoppingTime_const _ _)
  have hrT (ω : Ω) : ρ ω ≤ T := (min_le_right ..).trans ht
  have hc : ∀ᵐ ω ∂P, slice (stopField (liftTime ρ) f) ω =ᵐ[Clock.spaceTime T]
      slice (stopField (liftTime ρ) g) ω := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with p hp
    simp only [slice,stopField,liftTime,WithTop.coe_le_coe]
    split
    · rename_i hh
      exact hp (hh.2.trans (min_le_left ..))
    rfl
  filter_upwards [B.stop _ hf ρ hr hrT,B.stop _ hg ρ hr hrT,
    scalar_congr B ha (stop_l2 hf hr) (stop_l2 hg hr) hc] with ω h1 h2 h3 h
  have hρ : ρ ω = t := min_eq_right h
  rw [h1,h2,hρ] at h3
  exact h3

end Unified.LinearInputs16.Unique
