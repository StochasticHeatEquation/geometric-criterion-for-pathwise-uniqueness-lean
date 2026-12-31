import KilledPlan45
import DS5R16Killed

/-! An expanding window has two distinct deterministic calendars.
The evolution keeps the previous open interval at a cut. The survival
test uses the new one. Only the transition probabilities from the
support of the first calendar are identified. -/
noncomputable section
open Unified.Theory10.Window
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Theory07.Killing Unified.DotTakeover.L44
open DS5.RealRows
open scoped NNReal ENNReal
namespace SHEUnified.PairFive.Separate.Absolute
set_option maxHeartbeats 2000000
variable {J : ℕ} {x y K q : ℝ} {l r t T : ℝ≥0}

def graph (x K q : ℝ) (J : ℕ) : Set (ℝ≥0 × ℝ) :=
  {p | (p.1,p.2-x) ∈ dyadic45 J K q}

/-- Translate every stage and truncate the last stage at exactly T.
A cut attained exactly at T does not add a zero-duration stage. -/
theorem clip_plan {G : Set (ℝ≥0 × ℝ)} {steps : List Unified.DotTakeover.L44.Stage} (x : ℝ)
    (plan : Plan G steps t) (width : ∀ z ∈ steps, z.domain.1 < z.domain.2)
    (end_le : T ≤ t) :
    ∃ out, Plan {p : ℝ≥0 × ℝ | (p.1,p.2-x) ∈ G} out T ∧
      ∀ z ∈ out, z.domain.1 < z.domain.2 := by
  induction plan generalizing T with
  | start =>
    have h : T = 0 := le_antisymm end_le bot_le
    subst T
    exact ⟨[],.start,by simp⟩
  | @next steps z earlier hp fit ih =>
    have w : ∀ j ∈ steps, j.domain.1 < j.domain.2 :=
      fun j hj => width j (List.mem_cons_of_mem _ hj)
    by_cases old : T ≤ z.cut
    · exact ih w old
    have ht := lt_of_not_ge old
    obtain ⟨r0,h0,w0⟩ := ih w (le_refl z.cut)
    let b : Unified.DotTakeover.L44.Stage := ⟨z.cut,T-z.cut,(z.domain.1+x,z.domain.2+x)⟩
    have hlast : b.last = T := add_tsub_cancel_of_le ht.le
    have f : Fits {p : ℝ≥0 × ℝ | (p.1,p.2-x) ∈ G} b := by
      constructor
      · intro y hy
        have a : z.domain.1 < y-x ∧ y-x < z.domain.2 := fit.left (y-x) hy
        change z.domain.1+x < y ∧ y < z.domain.2+x
        constructor <;> linarith [a.1,a.2]
      intro s hs y
      have h : s ∈ Ioc z.cut z.last :=
        ⟨hs.1,(hs.2.trans_eq hlast).trans end_le⟩
      change (s,y-x) ∈ G ↔ z.domain.1+x < y ∧ y < z.domain.2+x
      rw [fit.inside s h (y-x)]
      change (z.domain.1 < y-x ∧ y-x < z.domain.2) ↔ _
      constructor <;> rintro ⟨a,d⟩ <;> constructor <;> linarith
    refine ⟨b :: r0,?_,?_⟩
    · have h := Plan.next h0 (z:=b) (tsub_pos_of_lt ht) f
      rwa [hlast] at h
    intro j hj
    rcases List.mem_cons.mp hj with eq|tail
    · subst j
      have a := width z (List.mem_cons_self)
      change z.domain.1+x < z.domain.2+x
      linarith
    exact w0 j tail

theorem actual_plan (x : ℝ) (hk : 0 < K) (hq : 2 < q) (small : s J ≤ 1/8)
    (start : (5:ℝ)/4 ≤ l) (stop : l ≤ 2) :
    ∃ steps, Plan (graph x K q J) steps (2-l) ∧
      ∀ z ∈ steps, z.domain.1 < z.domain.2 := by
  obtain ⟨r0,h0,mem⟩ := dyadic_plan45 J hk hq
  refine clip_plan x h0 ?_ ?_
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem z hz
    change -radius K q i < radius K q i
    linarith [radius_pos hk q i]
  have h : ((2-l : ℝ≥0) : ℝ) ≤ v J 0 := by
    rw [NNReal.coe_sub stop]
    have e : v J 0 = 1 - s J := by simp [v,s]
    rw [e]
    norm_num
    linarith
  simpa only [Real.toNNReal_coe] using Real.toNNReal_mono h

theorem fits_window (h : (r,y) ∈ graph x K q J) (l : ℝ≥0) :
    y ∈ window l x K q J (l+r) := by
  intro i hi hr
  rw [add_tsub_cancel_left] at hr
  have hc := stage_subset_closed J i _ hr
  exact h i hi hc.1 hc.2.2

theorem at_zero (hk : 0 < K) (hq : 2 < q) (small : s J ≤ 1/8)
    (l : ℝ≥0) (hy : y ∈ window l x K q J l) :
    ((0:ℝ≥0),y) ∈ graph x K q J := by
  have hj : 1 ≤ J := by
    by_contra! h
    rw [show J = 0 by omega] at small
    norm_num [s] at small
  have hi : J ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hj,le_rfl⟩
  have h0 := hy J hi (by
    rw [tsub_self]
    refine ⟨by simp [v],(2-l : ℝ≥0).coe_nonneg,Or.inl ?_⟩
    simpa using switch_pos hi)
  intro i h _ _
  exact h0.trans_le (radius_anti hk hq (Finset.mem_Icc.mp h).2)

/-- Away from the new starting time, each switching point is tested
from the left. Only positive-time Brownian marginals are used here. -/
theorem recover_switch {w : PathR} {i : ℕ} (hi : i ∈ Finset.Icc 1 J)
    (lt : r < t) (he : (t : ℝ) = v J (i-1))
    (clear : |y-x+w (t-r)| ≠ radius K q i)
    (inside : ∀ a ∈ Icc r t, v J i ≤ (a:ℝ) → (a:ℝ) < v J (i-1) →
      |y-x+w (a-r)| < radius K q i) :
    |y-x+w (t-r)| < radius K q i := by
  have a : (v J i).toNNReal < t := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (v_nonneg (Finset.mem_Icc.mp hi).2),he]
    exact switch_lt (Finset.mem_Icc.mp hi).1 J
  have h := max_lt lt a
  have hc : IsClosed {b : ℝ≥0 | |y-x+w (b-r)| ≤ radius K q i} :=
    isClosed_le (continuous_const.add (w.continuous.comp
      (show Continuous (fun b : ℝ≥0 => b-r) by simp only [NNReal.sub_def]; fun_prop))).abs continuous_const
  have incl : Ico (max r (v J i).toNNReal) t ⊆
      {b : ℝ≥0 | |y-x+w (b-r)| ≤ radius K q i} := by
    intro b hb
    obtain ⟨rb,lo⟩ := max_le_iff.mp hb.1
    exact (inside b ⟨rb,hb.2.le⟩ (Real.toNNReal_le_iff_le_coe.mp lo)
      ((NNReal.coe_lt_coe.mpr hb.2).trans_eq he)).le
  have hclose := closure_minimal incl hc
  rw [closure_Ico h.ne] at hclose
  exact lt_of_le_of_ne (hclose (right_mem_Icc.mpr h.le)) clear

/-- Elapsed and physical coordinates, including r=t and r=0. -/
theorem transition (hr : r ≤ t) (ht : t ≤ 2-l)
    (hy : (r,y) ∈ graph x K q J) :
    survive45 (graph x K q J) r t y =
      FarPair.survival Wiener coord (window l x K q J) (l+r) (l+t) y := by
  have clear : ∀ᵐ w ∂Wiener, ∀ i : ℕ, r < (v J (i-1)).toNNReal →
      |y-x+w ((v J (i-1)).toNNReal-r)| ≠ radius K q i := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases h : r < (v J (i-1)).toNNReal
    · exact (boundary_clear Wiener_brownian (tsub_pos_of_lt h) (y-x)
        (radius K q i)).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ e => False.elim (h e)
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [clear,Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w free hw
  change w 0 = 0 at hw
  change (∀ b ≤ t-r, (r+b,y+w b) ∈ graph x K q J) ↔
    ∀ u ∈ Icc (l+r) (l+t), y+w (u-(l+r)) ∈ window l x K q J u
  have eq (a : ℝ≥0) (h : r ≤ a) : l+a-(l+r) = a-r := by
    apply NNReal.eq
    rw [NNReal.coe_sub (add_le_add_right h _),NNReal.coe_sub h,NNReal.coe_add,NNReal.coe_add]
    ring
  constructor
  · intro h u hu
    have hlu := (le_self_add : l ≤ l+r).trans hu.1
    have le : u-l ≤ t := tsub_le_iff_left.mpr hu.2
    have ge : r ≤ u-l := (le_tsub_iff_left hlu).mpr hu.1
    have m := h (u-l-r) (tsub_le_tsub_right le r)
    rw [add_tsub_cancel_of_le ge] at m
    have e := fits_window m l
    rw [add_tsub_cancel_of_le hlu] at e
    have d := eq _ ge
    rw [add_tsub_cancel_of_le hlu] at d
    rwa [d]
  intro h b hb
  have le : r+b ≤ t := (le_tsub_iff_left hr).mp hb
  have seen (a : ℝ≥0) (ha : a ∈ Icc r t) :
      y+w (a-r) ∈ window l x K q J (l+a) := by
    have ha' := h (l+a) ⟨add_le_add_right ha.1 _,add_le_add_right ha.2 _⟩
    rwa [eq a ha.1] at ha'
  intro i hi hlo hhi
  change v J i ≤ ((r+b : ℝ≥0) : ℝ) at hlo
  change ((r+b : ℝ≥0) : ℝ) ≤ v J (i-1) at hhi
  change |y+w b-x| < radius K q i
  have old (a : ℝ≥0) (ha : a ∈ Icc r t) (low : v J i ≤ (a:ℝ))
      (up : (a:ℝ) < v J (i-1)) : |y-x+w (a-r)| < radius K q i := by
    have hstage : l+a-l ∈ stage J i ((2-l : ℝ≥0):ℝ) := by
      rw [add_tsub_cancel_left]
      exact ⟨low,NNReal.coe_le_coe.mpr (ha.2.trans ht),Or.inl up⟩
    rw [show y-x+w (a-r) = y+w (a-r)-x by ring]
    exact seen a ha i hi hstage
  rw [show y+w b-x = y-x+w b by ring]
  rcases hhi.lt_or_eq with hlt|he
  · simpa only [add_tsub_cancel_left] using old (r+b) ⟨le_self_add,le⟩ hlo hlt
  rcases eq_or_lt_of_le (show r ≤ r+b from le_self_add) with hz|hpos
  · have : b = 0 := by simpa using hz.symm
    subst b
    rw [hw,add_zero]
    exact hy i hi (by simpa using hlo) (by simpa using hhi)
  have es : (v J (i-1)).toNNReal = r+b := by rw [← he,Real.toNNReal_coe]
  have non := free i (by rwa [es])
  rw [es] at non
  simpa only [add_tsub_cancel_left] using recover_switch (w:=w) hi hpos he non
    (fun a ha => old a ⟨ha.1,ha.2.trans le⟩)

end SHEUnified.PairFive.Separate.Absolute
