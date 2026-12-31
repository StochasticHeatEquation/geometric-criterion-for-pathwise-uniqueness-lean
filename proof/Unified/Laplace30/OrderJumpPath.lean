import Unified.Laplace30.OrderSemigroup
import SHEUnified.R3.ActualIntensity
import Unified.Theory14.KilledClock
import RateIdentification

/-! Pathwise calculus for the actual finite list read from the global
chain. The list includes a mark exactly at the right endpoint. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14 Unified.Theory14.Dual SHEUnified.R3
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
set_option maxHeartbeats 380000

theorem split_at_marks {s t : ℝ} (hst : s ≤ t) {M : Set ℝ} (hm : M.Finite)
    {P : ℝ → ℝ → Prop}
    (refl : ∀ a, P a a)
    (step : ∀ a b, s ≤ a → a < b → b ≤ t → (∀ c ∈ M, c ∉ Ioo a b) → P a b)
    (join : ∀ a b c, s ≤ a → a ≤ b → b ≤ c → c ≤ t → P a b → P b c → P a c) :
    P s t := by
  suffices h : ∀ N : Set ℝ, N.Finite → ∀ a b, s ≤ a → a ≤ b → b ≤ t →
      (∀ z ∈ M, z ∈ Ioo a b → z ∈ N) → P a b from
    h M hm s t le_rfl hst le_rfl (fun _ hz _ => hz)
  intro N hn
  induction N,hn using Set.Finite.induction_on with
  | empty =>
    intro a b ha hab hb cover
    rcases hab.eq_or_lt with e|e
    · rw [e]; exact refl _
    exact step a b ha e hb fun z hz h => cover z hz h
  | @insert c N _ _ ih =>
    intro a b ha hab hb cover
    by_cases hc : c ∈ Ioo a b
    · refine join a c b ha hc.1.le hc.2.le hb
        (ih a c ha hc.1.le (hc.2.le.trans hb) ?_)
        (ih c b (ha.trans hc.1.le) hc.2.le hb ?_)
      · intro z hz h
        exact (mem_insert_iff.mp (cover z hz ⟨h.1,h.2.trans hc.2⟩)).resolve_left h.2.ne
      · intro z hz h
        exact (mem_insert_iff.mp (cover z hz ⟨hc.1.trans h.1,h.2⟩)).resolve_left h.1.ne'
    · exact ih a b ha hab hb fun z hz h =>
        (mem_insert_iff.mp (cover z hz h)).resolve_left fun e => hc (e ▸ h)

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {f x : Profile} {V W : ChainField Ω} {ω : Ω} {T : ℝ≥0}

def flowRate (L : Model D) (x w : Profile) :=
  Theory13.laplace D L.l x w * (-(L.l * ∑ i ∈ D, x i * rawDrift L w i))

def decrease (L : Model D) (x w : Profile) (i : ↥D) (z : ℝ) :=
  Theory13.laplace D L.l x w * (1 - exp (-(x i.val * z)))

def paidBetween (L : Model D) (x : Profile) (W : ChainField Ω) (ω : Ω)
    (A : ↥D → Finset Raw) (s t : ℝ) :=
  ∑ i : ↥D, ∑ p ∈ A i,
    if s < (p.1:ℝ) ∧ (p.1:ℝ) ≤ t then decrease L x (W (p.1,ω)) i p.2.1 else 0

theorem paidBetween_add (L : Model D) (x : Profile) (W : ChainField Ω) (ω : Ω)
    (A : ↥D → Finset Raw) {s u t : ℝ} (hu : s ≤ u) (ht : u ≤ t) :
    paidBetween L x W ω A s u + paidBetween L x W ω A u t =
      paidBetween L x W ω A s t := by
  simp only [paidBetween, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases h : (p.1 : ℝ) ≤ u
  · simp [h,h.trans ht,not_lt.mpr h]
  · simp [h,lt_of_not_ge h,lt_of_le_of_lt hu (lt_of_not_ge h)]

theorem gap_paid (h : GlobalDynamics L N f V W ω) (x : Profile)
    {A : ↥D → Finset Raw}
    (recA : ∀ i : ↥D, ∀ p, p ∈ A i ↔ (i.val,p) ∈ acceptedMarks L N W ω ∧ p.1 ≤ T)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (gap : ∀ i : ↥D, ∀ p ∈ A i, (p.1:ℝ) ∉ Ioo s t) :
    Theory13.laplace D L.l x (W (t.toNNReal,ω)) =
      Theory13.laplace D L.l x (V (t.toNNReal,ω)) + paidBetween L x W ω A s t := by
  have hp := Real.toNNReal_pos.mpr (h0.trans_lt hst)
  have atT (i : ↥D) (p : Raw) (hm : p ∈ A i)
      (ok : s < (p.1:ℝ) ∧ (p.1:ℝ) ≤ t) : p.1 = t.toNNReal :=
    by rw [← ok.2.eq_or_lt.resolve_right (fun e => gap i p hm ⟨ok.1,e⟩),Real.toNNReal_coe]
  by_cases j : V (t.toNNReal,ω) = W (t.toNNReal,ω)
  · rw [j]
    refine (add_zero _).symm.trans (congrArg (Theory13.laplace D L.l x (W (t.toNNReal,ω)) + ·) ?_)
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p hm => ite_eq_right fun ok => ?_
    exact (h.changes _ hp).mpr ⟨_,((recA i p).mp hm).1,atT i p hm ok⟩ j
  obtain ⟨⟨i,p⟩,ha,e⟩ := (h.changes _ hp).mp j
  change p.1 = _ at e
  have ep : (p.1:ℝ) = t := by rw [e,Real.coe_toNNReal _ (h0.trans_lt hst).le]
  let i₀ : ↥D := ⟨i,ha.1⟩
  have hmem : p ∈ A i₀ := (recA i₀ p).mpr ⟨ha,NNReal.coe_le_coe.mp (ep.trans_le ht)⟩
  have unique (k : ↥D) (q : Raw) (hq : q ∈ A k)
      (ok : s < (q.1:ℝ) ∧ (q.1:ℝ) ≤ t) : (k.val,q) = (i,p) :=
    h.simple ((recA k q).mp hq).1 ha ((atT k q hq ok).trans e.symm)
  have eq : paidBetween L x W ω A s t = decrease L x (W (t.toNNReal,ω)) i₀ p.2.1 := by
    unfold paidBetween
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem p hmem]
      · rw [ite_eq_left ⟨hst.trans_eq ep.symm,ep.le⟩,e]
      · intro q hq hne
        exact ite_eq_right fun ok => hne (congrArg Prod.snd (unique _ _ hq ok))
    · intro k _ hne
      refine Finset.sum_eq_zero fun q hq => ite_eq_right fun ok => ?_
      exact hne (Subtype.ext (congrArg Prod.fst (unique _ _ hq ok)))
  have post : Theory13.laplace D L.l x (V (t.toNNReal,ω)) =
      Theory13.laplace D L.l x (W (t.toNNReal,ω)) * exp (-(x i * p.2.1)) := by
    rw [← Theory13.laplace_jump L.hl x _ ha.1 p.2.1,← e]
    unfold Theory13.laplace
    congr 3
    exact Finset.sum_congr rfl fun k hk => congrArg (x k * ·) (h.jump _ ha k hk)
  rw [post,eq]
  unfold decrease i₀
  dsimp only
  ring

theorem laplace_gap (h : GlobalDynamics L N f V W ω) (x : Profile)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (gap : ∀ p ∈ acceptedMarks L N W ω, (p.2.1:ℝ) ∉ Ioo s t)
    (hi : IntervalIntegrable (fun r => flowRate L x (V (r.toNNReal,ω))) volume s t) :
    (∫ r in s..t, flowRate L x (V (r.toNNReal,ω))) =
      Theory13.laplace D L.l x (W (t.toNNReal,ω)) -
      Theory13.laplace D L.l x (V (s.toNNReal,ω)) := by
  have ht := hs.trans_lt hst
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f:=fun r => Theory13.laplace D L.l x (V (r.toNNReal,ω))) hst ?_ hi ?_ ?_
  · intro r hr
    have d := h.drift r (hs.trans_lt hr.1) (fun p hp eq => gap p hp (eq.symm ▸ hr))
    exact (((HasDerivAt.fun_sum (u:=D) (A:=fun i (r : ℝ) => x i * V (r.toNNReal,ω) i)
      (A':=fun i => x i * rawDrift L (V (r.toNNReal,ω)) i)
      (fun i hi => (d i hi).const_mul (x i))).const_mul L.l).neg).exp
  · unfold Theory13.laplace
    apply Tendsto.rexp
    apply Tendsto.neg
    apply Tendsto.const_mul
    refine tendsto_finsetSum D fun i hi => Tendsto.const_mul _ ?_
    exact (right_real (s:=s) (h.right _ i hi)).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  · unfold Theory13.laplace
    apply Tendsto.rexp
    apply Tendsto.neg
    apply Tendsto.const_mul
    refine tendsto_finsetSum D fun i hi => Tendsto.const_mul _ ?_
    exact (h.left _ (Real.toNNReal_pos.mpr ht) i hi).comp (toNNReal_left ht)

theorem jump_identity (h : GlobalDynamics L N f V W ω) (x : Profile)
    {A : ↥D → Finset Raw}
    (recA : ∀ i : ↥D, ∀ p, p ∈ A i ↔ (i.val,p) ∈ acceptedMarks L N W ω ∧ p.1 ≤ T)
    (hi : IntegrableOn (fun r : ℝ => flowRate L x (V (r.toNNReal,ω))) (Ioc 0 (T:ℝ))) :
    (∫ r in (0:ℝ)..(T:ℝ), flowRate L x (V (r.toNNReal,ω))) =
      Theory13.laplace D L.l x (V (T,ω)) - Theory13.laplace D L.l x (V (0,ω)) +
      ∑ i : ↥D, ∑ p ∈ A i, decrease L x (W (p.1,ω)) i p.2.1 := by
  let Y := fun r : ℝ => Theory13.laplace D L.l x (V (r.toNNReal,ω))
  let G := fun r : ℝ => flowRate L x (V (r.toNNReal,ω))
  have ig (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      IntervalIntegrable G volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hi.mono_set (Ioc_subset_Ioc hs ht))
  have e : (∫ r in (0:ℝ)..(T:ℝ), G r) = Y T - Y 0 + paidBetween L x W ω A 0 T := by
    refine split_at_marks (P:=fun s t => (∫ r in s..t, G r) =
      Y t - Y s + paidBetween L x W ω A s t) T.coe_nonneg
      ((h.finite T).image (fun a => (a.2.1:ℝ))) ?_ ?_ ?_
    · intro a
      rw [intervalIntegral.integral_same,sub_self,zero_add]
      symm
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ =>
        ite_eq_right fun h => h.1.not_ge h.2
    · intro s t hs hst ht gap
      have openGap (p) (hp : p ∈ acceptedMarks L N W ω) : (p.2.1:ℝ) ∉ Ioo s t := by
        intro he
        exact gap _ ⟨p,⟨hp,NNReal.coe_le_coe.mp (he.2.le.trans ht)⟩,rfl⟩ he
      have e₁ := laplace_gap h x hs hst openGap (ig s t hs hst.le ht)
      have e₂ := gap_paid h x recA hs hst ht
        (fun i p hp => openGap _ ((recA i p).mp hp).1)
      unfold G Y
      rw [e₁,e₂]
      ring
    · intro s u t hs su ut ht a b
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ig s u hs su (ut.trans ht)) (ig u t (hs.trans su) ut ht),a,b,
        ← paidBetween_add L x W ω A su ut]
      ring
  simp only [Y,G,Real.toNNReal_coe,Real.toNNReal_zero] at e
  rw [e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := (recA i p).mp hp
  exact ite_eq_left ⟨NNReal.coe_pos.mpr h₁.2.2.1,NNReal.coe_le_coe.mpr h₂⟩

end Unified.Laplace30.DualOrder.Lattice
