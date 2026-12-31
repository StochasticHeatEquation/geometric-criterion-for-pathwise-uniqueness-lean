import L43.Cauchy
import L43.Orig

/-! A finite initial segment of lower cutoffs can lie above the cap.
Also match any two independent mass budgets on their own stopping event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)
variable [F.IsComplete P] [F.IsRightContinuous] {δ : ℝ} {g : ScalarField Ω}

/- Changing finitely many input fields, even to very large fields, cannot
change the pathwise L² convergence in probability. -/
omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem field_limit_tail {Y : ℕ → ScalarField Ω}
    (h : FieldLimit F P T Y v) (he : ∀ᶠ j in atTop, Y j = H j)
    (hp : ∀ j, PredictableField F (H j)) (hf : ∀ j, Square P T univ (H j)) :
    FieldLimit F P T H v := by
  refine ⟨hp,h.target,hf,h.finite,?_⟩
  have ht := h.gap
  rw [tendstoInMeasure_iff_dist] at ht ⊢
  intro b h0
  refine (ht b h0).congr' ?_
  filter_upwards [he] with j hj
  rw [hj]

include hm in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem trim_above (hε : ∀ j, 0 < ε j) (he : Tendsto ε atTop (𝓝 0))
    (hx : ∀ j, Solves D A T U (ε j) M c (H j) G)
    (hw : Solves D A T U M M c u G) :
    ∃ (δ : ℕ → ℝ) (Y : ℕ → ScalarField Ω),
      (∀ j, 0 < δ j) ∧ (∀ j, δ j ≤ M) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ j, Solves D A T U (δ j) M c (Y j) G) ∧ ∀ᶠ j in atTop, Y j = H j := by
  let Y := fun j => if ε j ≤ M then H j else u
  refine ⟨fun j => min (ε j) M,Y,fun j => lt_min (hε j) hm,fun j => min_le_right _ _,?_,?_,?_⟩
  · refine he.congr' ?_
    filter_upwards [he.eventually (gt_mem_nhds hm)] with j hj
    exact (min_eq_left hj.le).symm
  · intro j
    rcases le_or_gt (ε j) M with hj|hj
    · simpa only [Y,min_eq_left hj,ite_eq_left hj] using hx j
    · simpa only [Y,min_eq_right hj.le,ite_eq_right hj.not_ge] using hw
  · filter_upwards [he.eventually (gt_mem_nhds hm)] with j hj
    exact ite_eq_left hj.le

include hm in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem AllBands.any_sequence (h : AllBands D A T U M c v G)
    (hε : ∀ j, 0 < ε j) (he : Tendsto ε atTop (𝓝 0))
    (hx : ∀ j, Solves D A T U (ε j) M c (H j) G) :
    FieldLimit F P T H v := by
  obtain ⟨w,hw⟩ := h.2.1 M hm.le
  obtain ⟨δ,Y,hp,hd,ht,hy,hseq⟩ := trim_above D hm A hε he hx hw
  exact field_limit_tail (h.2.2 δ Y hp hd ht hy) hseq
    (fun j => (hx j).1) (fun j => (hx j).2.1)

include hu hb hm hc in
theorem any_square_sequence (hA : RestrictsHeat A)
    (hp : PredictableField F g) (hf : energy P T 0 g ≠ ∞)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω) :
    ∃ v, Capped D A T U M c v G ∧ energy P T 0 v ≠ ∞ ∧
      ∀ (ε : ℕ → ℝ) (H : ℕ → ScalarField Ω), (∀ j, 0 < ε j) →
        Tendsto ε atTop (𝓝 0) → (∀ j, Solves D A T U (ε j) M c (H j) G) →
        Tendsto (fun j => energy P T 0 (H j - v)) atTop (𝓝 0) ∧ FieldLimit F P T H v := by
  obtain ⟨v,hv,hf',h⟩ := killed_predictable_limit D hu hb hm A hc hA hp hf hg
  obtain ⟨w,hw,_⟩ := picard D hu hb hm A hc hA hm.le hp hf hg
  refine ⟨v,hv,hf',?_⟩
  intro ε H hε he hx
  obtain ⟨δ,Y,hp',hd,ht,hy,hseq⟩ := trim_above D hm A hε he hx hw
  obtain ⟨hm',hl⟩ := (h δ Y hp' hd ht hy).1
  refine ⟨hm'.congr' ?_,field_limit_tail hl hseq (fun j => (hx j).1) (fun j => (hx j).2.1)⟩
  filter_upwards [hseq] with j hj
  rw [hj]

include hu hb hm hc in
theorem match_two_budgets (hξ : Measurable[F 0] ξ) (r b : ℝ≥0) (hd : 0 ≤ δ)
    (hx : Solves D A T U δ M c u (data I K ξ))
    (hy : Solves D A T U δ M c v (data (I.limit b) K (clip ξ r))) :
    (∀ᵐ ω ∂P, (ξ ω).mass ≤ r → ∀ᵐ p ∂box T univ,
      (p.1 : WithTop ℝ≥0) ≤ I.hit b ω → u p.1 ω p.2 = v p.1 ω p.2) ∧
    (∀ᵐ ω ∂P, (ξ ω).mass ≤ r → ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      (p.1 : WithTop ℝ≥0) ≤ I.hit b ω → u p.1 ω p.2.1 = v p.1 ω p.2.1) := by
  let E := {ω | (ξ ω).mass ≤ r}
  have hE : MeasurableSet[F 0] E := measurableSet_le (Inserts.mass_known.comp hξ) measurable_const
  have he : ∀ᵐ ω ∂P, ω ∈ E → ∀ᵐ p ∂Clock.spaceTime T,
      (p.1.toNNReal : WithTop ℝ≥0) ≤ I.hit b ω →
      data I K ξ ω p = data (I.limit b) K (clip ξ r) ω p := by
    filter_upwards with ω hω
    filter_upwards with p ht
    rw [data,data,I.input_eq _ _ _ ht]
    simp only [beforeInput,initial,clip,ite_eq_left (show (ξ ω).mass ≤ r from hω)]
  have h := killed_band_stopped_locality D hu hb hm A hc hd hE (I.stop_hit b)
    hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 hy.2.2 he
  refine ⟨h,?_⟩
  have hstop := eventTime_stop hE (I.stop_hit b)
  have ha : ∀ᵐ ω ∂P, ∀ᵐ q ∂box T univ,
      (q.1 : WithTop ℝ≥0) ≤ eventTime E (I.hit b) ω → u q.1 ω q.2 = v q.1 ω q.2 := by
    filter_upwards [h] with ω hw
    by_cases he : ω ∈ E
    · simpa only [eventTime,ite_eq_left he] using hw he
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)]
      with p hp ht
    rw [eventTime,ite_eq_right he] at ht
    exact False.elim (hp.1.1.not_ge (WithTop.coe_le_coe.mp ht))
  filter_upwards [stopped_equal_at_atoms D hx.1 hy.1 hstop ha] with ω hw he
  simpa only [eventTime,ite_eq_left (show ω ∈ E from he)] using hw

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.AllBands.any_sequence
#print axioms Unified.Theory11.BandClosure.any_square_sequence
#print axioms Unified.Theory11.BandClosure.match_two_budgets
