import Unified.LinearUnique16.State
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

open Classical in
def eventCut (σ : Ω → ℝ≥0) (t : ℝ≥0) (E : Set Ω) (ω : Ω) :=
  if ω ∈ E then t else min (σ ω) t

lemma event_stop (hs : IsStoppingTime F (liftTime σ)) {E : Set Ω}
    (hE : MeasurableSet[hs.measurableSpace] E) (t : ℝ≥0) :
    IsStoppingTime F (liftTime (eventCut σ t E)) := by
  classical
  intro r
  by_cases ht : t ≤ r
  · have he : {ω | liftTime (eventCut σ t E) ω ≤ r} = univ := by
      ext ω
      simp only [Set.mem_setOf_eq,liftTime,eventCut,WithTop.coe_le_coe,Set.mem_univ,iff_true]
      split
      · exact ht
      exact (min_le_right ..).trans ht
    rw [he]
    exact MeasurableSet.univ
  · have he : {ω | liftTime (eventCut σ t E) ω ≤ r} = Eᶜ ∩ {ω | liftTime σ ω ≤ r} := by
      ext ω
      change ((eventCut σ t E ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)) ↔
        (ω ∉ E ∧ (σ ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0))
      rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
      by_cases hh : ω ∈ E
      · rw [eventCut,if_pos hh]
        exact iff_of_false ht (fun h => h.1 hh)
      · rw [eventCut,if_neg hh,min_le_iff]
        exact ⟨fun h => ⟨hh,h.resolve_right ht⟩,fun h => Or.inl h.2⟩
    rw [he]
    exact ((hs.measurableSet _).mp hE.compl).2 r

lemma stop_min {ρ : Ω → ℝ≥0} (hs : IsStoppingTime F (liftTime σ))
    (hr : IsStoppingTime F (liftTime ρ)) :
    IsStoppingTime F (liftTime (fun ω => min (σ ω) (ρ ω))) := by
  have he : liftTime (fun ω => min (σ ω) (ρ ω)) =
      fun ω => min (liftTime σ ω) (liftTime ρ ω) := by
    funext ω
    simp [liftTime]
  rw [he]
  exact hs.min hr

def level (T : ℝ≥0) (u v : ScalarField Ω) (n : ℕ) := cut (fun _ => T) (u-v) n

lemma level_stop [F.IsRightContinuous] (hp : PredictableField F (u-v)) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (liftTime (level T u v n)) :=
  cut_stop (σ:=fun _ => T) (isStoppingTime_const _ _) hp n

lemma level_l2 [F.IsRightContinuous] [IsProbabilityMeasure P]
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v) (n : ℕ) :
    (∫⁻ ω, ∫⁻ p, ‖slice (diffAt (level T u v n) u v) ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞ := by
  have hp := hu.stopped hv (level_stop (hu.sub hv).pred T n)
  have he := cut_bound (T:=T) (P:=P) (fun _ => T) n hp.pred (by norm_num : (0:ℝ)<1)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (show ENNReal.ofReal (Real.exp (1*(T:ℝ))) ≠ ∞ from ENNReal.ofReal_ne_top) he) ?_
  rw [energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => cost_lower T _ (by norm_num)

open Classical in
/-- Energy of the localized difference on the short right interval in a
single cell known at the stopping time. -/
def cellEnergy (T : ℝ≥0) (σ : Ω → ℝ≥0) (u v : ScalarField Ω) (n : ℕ)
    (E : Set Ω) (t : ℝ≥0) (ω : Ω) :=
  ∫⁻ p, if ω ∈ E ∧ σ ω < p.1.toNNReal ∧ p.1.toNNReal ≤ t then
    ‖slice (diffAt (level T u v n) u v) ω p‖ₑ ^ 2 else 0 ∂Clock.spaceTime T

lemma cell_finite [F.IsRightContinuous] [IsProbabilityMeasure P]
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v) (n : ℕ)
    (E : Set Ω) (σ : Ω → ℝ≥0) (t : ℝ≥0) :
    (∫⁻ ω, cellEnergy T σ u v n E t ω ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top (level_l2 hu hv n) ?_
  apply lintegral_mono
  intro ω
  apply lintegral_mono
  intro p
  classical
  change (if ω ∈ E ∧ σ ω < p.1.toNNReal ∧ p.1.toNNReal ≤ t then
      ‖slice (diffAt (level T u v n) u v) ω p‖ₑ ^ 2 else 0) ≤
      ‖slice (diffAt (level T u v n) u v) ω p‖ₑ ^ 2
  split
  · exact le_rfl
  · exact zero_le

open Classical in
def cellError (B : Integral P F T) (Q : Rows A) (D : Set ℝ)
    (b u v : ScalarField Ω) (f : ℝ → ℝ) (n : ℕ) (E : Set Ω) (t : ℝ≥0) (ω : Ω) :=
  if ω ∈ E ∧ t ≤ level T u v n ω then
    ‖B.scalar (testField D Q f t b u) t ω - B.scalar (testField D Q f t b v) t ω‖ₑ ^ 2 else 0

set_option maxHeartbeats 850000 in
theorem endpoint_cell [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (ht : t ≤ T)
    (n : ℕ) {E : Set Ω} (hE : MeasurableSet[hs.measurableSpace] E) :
    (∫⁻ ω, cellError B Q D b u v f n E t ω ∂P) ≤
      (B.a:ℝ≥0∞) * (ENNReal.ofReal (M*L) ^ 2 * ∫⁻ ω, cellEnergy T σ u v n E t ω ∂P) := by
  classical
  let θ := fun ω => min (eventCut σ t E ω) (level T u v n ω)
  have hθ := stop_min (event_stop hs hE t) (level_stop (hu.1.sub hv.1).pred T n)
  have htθ (ω : Ω) : θ ω ≤ T := (min_le_right ..).trans (cut_le (fun _ => T) (u-v) n ω)
  let X := testField D Q f t b u
  let Y := testField D Q f t b v
  let Z := stopField (liftTime θ) X - stopField (liftTime θ) Y
  have hx := test_input hd hD hf hm t hb hu.1
  have hy := test_input hd hD hf hm t hb hv.1
  have hx' := stop_l2 hx hθ
  have hy' := stop_l2 hy hθ
  have hz : FieldL2 P F T Z := hx'.sub hy'
  have hh := tested_agree hD hb Q f t (fields B ha Q hD hb hc hs hT hR hu hv)
  have he : (∫⁻ ω, ∫⁻ p, ‖slice Z ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≤
      ENNReal.ofReal (M*L) ^ 2 * ∫⁻ ω, cellEnergy T σ u v n E t ω ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [hh] with ω hw
    change (∫⁻ p, ‖slice Z ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤ _ * cellEnergy T σ u v n E t ω
    rw [cellEnergy, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [hw] with p hp
    have eh : slice Z ω p = if 0 < p.1.toNNReal ∧ p.1.toNNReal ≤ θ ω then
        slice X ω p - slice Y ω p else 0 := by
      simp only [Z,slice,Pi.sub_apply,stopField,liftTime,WithTop.coe_le_coe]
      split <;> simp
    rw [eh]
    split
    · rename_i h
      by_cases hl : p.1.toNNReal ≤ σ ω
      · have e : slice X ω p = slice Y ω p := hp hl
        rw [e,sub_self,eNorm_zero,zero_pow (by decide : 2 ≠ 0)]
        exact zero_le
      have hr : p.1.toNNReal ≤ level T u v n ω := h.2.trans (min_le_right ..)
      have h' : p.1.toNNReal ≤ eventCut σ t E ω := h.2.trans (min_le_left ..)
      have ha' : ω ∈ E := by
        by_contra h0
        rw [eventCut,if_neg h0] at h'
        exact hl (h'.trans (min_le_left ..))
      rw [eventCut,if_pos ha'] at h'
      rw [if_pos (And.intro ha' (And.intro (lt_of_not_ge hl) h')),← mul_pow]
      have e : slice X ω p - slice Y ω p =
          (propTest D Q f t p.1.toNNReal p.2 * b p.1.toNNReal ω p.2) *
          slice (diffAt (level T u v n) u v) ω p := by
        simp only [X,Y,slice,testField,diffAt,liftTime,WithTop.coe_le_coe,ite_eq_left hr,
          Pi.sub_apply,mul_sub,mul_assoc]
      rw [e,eNorm_mul]
      apply pow_le_pow_left₀ zero_le
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (test_bound hd hD hm t _ _) (hb.bound _ _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hm 0)))
    · rw [eNorm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact zero_le
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (cell_finite hu.1 hv.1 n E σ t)) he
  refine le_trans ?_ ((B.scalar_variance _ hz hfin).trans (mul_le_mul_of_nonneg_left he zero_le))
  apply lintegral_mono_ae
  filter_upwards [B.stop _ hx θ hθ htθ,B.stop _ hy θ hθ htθ,scalar_sub B hx' hy']
    with ω ex ey ez
  rw [cellError]
  split
  · rename_i h
    have eθ : θ ω = t := by simp only [θ,eventCut,if_pos h.1,min_eq_left h.2]
    change B.scalar Z T ω = _ at ez
    rw [ez,ex,ey,eθ]
  · exact zero_le

end Unified.LinearInputs16.Unique
