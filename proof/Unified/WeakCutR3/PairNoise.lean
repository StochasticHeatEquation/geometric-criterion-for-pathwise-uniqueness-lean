import Unified.WeakCutR3.PairClock
import Unified.MildRestart
import Unified.ConvStable
import Unified.ConvWalsh

/-! Simultaneous local estimates on the original noise.
The same n is used for both integrals and for every past event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Conv Unified.Local17.Short Unified.Stable
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SHEUnified.Group11.Pair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    {G : Set Ω}

open G17Closed.Actual (clip white_local)
open G17Closed.Weighted (before)
variable {n : ℕ} {U : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → Conv.Space}

def ident := ContinuousLinearMap.id ℝ Conv.Space

omit m in
theorem past_heat {z : ℝ} {B : Conv.Space →L[ℝ] Conv.Space} (hB : Cut z B)
    (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    past z.toNNReal ident B (heat T H) := by
  intro s ω y hs
  change B (H s ω y • atom T s y) = 0
  rw [map_smul]
  suffices h : B (atom T s y) = 0 by simp [h]
  apply Lp.ext
  filter_upwards [hB (atom T s y),atom_ae T s y,
    Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp he hz
  rw [hp,hz]
  by_cases h : p ∈ before z
  · have lt := ((show p.1 < z from h).trans_le (Real.le_coe_toNNReal _)).trans
      (NNReal.coe_lt_coe.mpr hs)
    rw [indicator_of_mem h,he,ite_eq_right (fun h' => lt.not_ge h'.1.le)]
    rfl
  rw [indicator_of_notMem h]
  rfl

omit m in
theorem clip_heat (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) :
    heat T (Unified.Local17.Short.stopped a r T H n) =
      clip (fun ω => (cap a r T H n ω : WithTop ℝ≥0)) (fun s ω y => ident (heat T H s ω y)) := by
  funext s ω y
  simp only [heat,Unified.Local17.Short.stopped,stopField,clip,ident,ContinuousLinearMap.id_apply]
  split_ifs <;> first | rfl | exact zero_smul ℝ (atom T s y)

theorem output_agree {σ : Ω → ℝ≥0}
    (h : ∀ z : ℚ, ∀ B : Conv.Space →L[ℝ] Conv.Space, Cut z B →
      ∀ᵐ ω ∂P, (z:ℝ).toNNReal ≤ σ ω → B (M T ω) = B (V T ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂strip r (σ ω), M T ω p = V T ω p := by
  choose B hB using fun z : ℚ => output_cut (z:ℝ)
  filter_upwards [ae_all_iff.mpr fun z => h z (B z) (hB z)] with ω hw
  have he (z : ℚ) : ∀ᵐ p ∂volume, p.1 < (z:ℝ) → (z:ℝ).toNNReal ≤ σ ω →
      M T ω p = V T ω p := by
    filter_upwards [hB z (M T ω),hB z (V T ω)] with p hm hv hp hs
    rw [hw z hs,indicator_of_mem (show p ∈ before z from hp)] at hm
    rw [indicator_of_mem (show p ∈ before z from hp)] at hv
    exact hm.symm.trans hv
  have hm : strip r (σ ω) = (volume : Measure (ℝ × ℝ)).restrict (window r (σ ω)) := by
    unfold strip window
    rw [Measure.volume_eq_prod ℝ ℝ,Measure.restrict_prod_eq_prod_univ]
  rw [hm]
  apply (ae_restrict_iff' (measurable_window ..)).mpr
  filter_upwards [ae_all_iff.mpr he] with p hp hz
  obtain ⟨z,hz₁,hz₂⟩ := exists_rat_btwn hz.1.2
  exact hp z hz₁ (Real.toNNReal_le_iff_le_coe.mpr hz₂.le)

def jumpK (α : Stable.Index) (q : ℝ) :=
  ENNReal.ofReal (Tail.stableConst (finiteConstant α).toReal α.val q)

def whiteK (q : ℝ) := ENNReal.ofReal (Tail.gaussConst q)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : MarkedPRM α P F}
    {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ ℝ}

/-- Scalar Walsh agreement extends to the random endpoint by continuity. -/
theorem white_scalar {p : Tail.Pred F H} {f : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞}
    (j : Tail.Walsh W b p f J)
    (l : Tail.Walsh W b (stop_pred p 2 r T n) (stop_fin P (by norm_num : (0:ℝ)<2) r T H n) U) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc r (cap 2 r T H n ω), J t ω = U t ω := by
  have ht (t : ℝ≥0) : ∀ᵐ ω ∂P, t ≤ cap 2 r T H n ω → J t ω = U t ω := by
    obtain ⟨h,hf,he⟩ := j.scalarize (1:ℝ)
    obtain ⟨k,kf,ke⟩ := l.scalarize (1:ℝ)
    have eq := white_local W h k hf kf (cap_stop p 2 r T n) (by
      intro s ω y hs hs'
      simp only [Tail.window,Unified.Local17.Short.stopped,stopField,ite_eq_left (And.intro hs hs')]) t
    filter_upwards [he,ke,eq] with ω hj hl hw hle
    have e := (hj t).trans
      ((congrArg (Real.sqrt 2 * ·) (hw (WithTop.coe_le_coe.mpr hle))).trans (hl t).symm)
    simpa only [Real.inner_apply,one_mul] using e
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [(ae_ball_iff hs).mpr (fun t _ => ht t),j.zero,l.zero] with ω hw h0 h1 t ht'
  by_cases hh : r = cap 2 r T H n ω
  · have e : t = r := le_antisymm (ht'.2.trans hh.ge) ht'.1
    rw [e,h0 r le_rfl,h1 r le_rfl]
  have hc : Ioo r (cap 2 r T H n ω) ⊆ {s | J s ω = U s ω} := by
    apply (hd.open_subset_closure_inter isOpen_Ioo).trans
    exact closure_minimal (fun s h => hw s h.2 h.1.2.le) (isClosed_eq (j.2.1 ω) (l.2.1 ω))
  have hcc := closure_minimal hc (isClosed_eq (j.2.1 ω) (l.2.1 ω))
  rw [closure_Ioo hh] at hcc
  exact hcc ht'

theorem white_maximal (hq : 1 ≤ q)
    {p : Tail.Pred F H} {f : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞}
    (j : Tail.Walsh W b p f J)
    (k : Tail.Walsh W basis (heat_pred p T) (heat_fin (by norm_num : (0:ℝ)<2) f) M) :
    Maximal P F 2 q r T H J M (whiteK q) := by
  intro n
  have ha : (0:ℝ) < 2 := by norm_num
  have ps := stop_pred p 2 r T n
  have fs := stop_fin P ha r T H n
  obtain ⟨U,hu⟩ := Tail.walsh_exists b W ps fs
  obtain ⟨V,hv⟩ := Tail.walsh_exists basis W (heat_pred ps T) (heat_fin ha fs)
  have eh : ∀ᵐ ω ∂P, ∀ᵐ z ∂strip r (cap 2 r T H n ω), M T ω z = V T ω z := by
    apply output_agree
    intro z B hB
    let L := clip (fun ω => (cap 2 r T H n ω : WithTop ℝ≥0))
      (fun s ω y => ident (heat T H s ω y))
    have hx : ∃ (p' : Tail.Pred F L) (f' : ∀ᵐ ω ∂P, Tail.clock 2 r T L ω ≠ ∞),
        Tail.Walsh W basis p' f' V := by
      unfold L
      rw [← clip_heat]
      exact ⟨_,_,hv⟩
    obtain ⟨p',f',hv'⟩ := hx
    have e := white_agreement (cap_stop p 2 r T n) (past_heat hB T H) k hv'
    exact e.mono fun ω h hs => h (WithTop.coe_le_coe.mpr hs)
  have mu := Tail.maximum_meas hu.1 (fun ω => (hu.2.1 ω).isCadlag) r T
  have mv := Tail.maximum_meas hv.1 (fun ω => (hv.2.1 ω).isCadlag) r T
  refine ⟨U,V,?_,mu.add mv,fun G hG => add_max ha (zero_lt_one.trans_le hq) mu
    (hu.gaussian_maximal_clock hG hq) (hv.gaussian_maximal_clock hG hq)⟩
  filter_upwards [white_scalar j hu,hu.zero,hv.zero,eh] with ω hw h0 h1 he
  exact ⟨hw,h0 r le_rfl,h1 r le_rfl,he⟩

/-- For jumps we subtract the part strictly later than the cap. -/
theorem jump_scalar (p : Tail.Pred F H)
    (j : Compensated D (markedSlice (fun ω s y => H s ω y) r T univ) J)
    (l : Tail.Jump b D (Unified.Local17.Short.stopped α.val r T H n) r T univ U) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc r (cap α.val r T H n ω), J t ω = U t ω := by
  let σ := cap α.val r T H n
  let g := markedSlice (fun ω s y => H s ω y) r T univ
  have h := j.sub (j.after_stop (cap_stop p α.val r T n))
  have e : g - (later σ).indicator g =
      markedSlice (fun ω s y => Unified.Local17.Short.stopped α.val r T H n s ω y) r T univ := by
    funext z
    by_cases ht : z.2 ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc r T
    · have hs : 0 < z.2.1 := lt_of_le_of_lt (show (0:ℝ≥0) ≤ r from bot_le) ht.2.1
      simp only [Pi.sub_apply,g,markedSlice,indicator_of_mem ht,Unified.Local17.Short.stopped,stopField,
        hs,true_and,WithTop.coe_le_coe]
      by_cases he : z.2.1 ≤ cap α.val r T H n z.1
      · rw [ite_eq_left he,indicator_of_notMem (show z ∉ later σ from not_lt.mpr he),sub_zero]
      · rw [ite_eq_right he,indicator_of_mem (show z ∈ later σ from lt_of_not_ge he)]
        simp only [g,markedSlice,indicator_of_mem ht,sub_self,zero_mul]
    rw [Pi.sub_apply]
    have hg : g z = 0 := indicator_of_notMem ht _
    have hl : (later σ).indicator g z = 0 := by
      by_cases he : z ∈ later σ <;> simp [he,hg]
    rw [hg,hl,sub_self]
    exact (indicator_of_notMem ht _).symm
  have k := l.scalarize (stop_pred p α.val r T n) MeasurableSet.univ
    (stop_fin P (zero_lt_one.trans α.property.1) r T H n) (1:ℝ)
  simp only [Real.inner_apply,one_mul] at k
  have hh : Compensated D (g - (later σ).indicator g)
      (fun t ω => J t ω - (J t ω - J (min (σ ω) t) ω)) := h
  rw [e] at hh
  filter_upwards [hh.unique k] with ω hw t ht
  simpa only [min_eq_right (show t ≤ σ ω from ht.2),sub_sub_cancel] using hw t

theorem jump_maximal (hq : 1 ≤ q) (hqa : q < α.val)
    (p : Tail.Pred F H) (f : ∀ᵐ ω ∂P, Tail.clock α.val r T H ω ≠ ∞)
    (j : Compensated D (markedSlice (fun ω s y => H s ω y) r T univ) J)
    (k : Tail.Jump basis D (heat T H) r T univ M) :
    Maximal P F α.val q r T H J M (jumpK α q) := by
  obtain ⟨s,hs,⟨c⟩⟩ := Tail.basis_exists ℝ
  letI : Countable s := hs.to_subtype
  intro n
  have ha := zero_lt_one.trans α.property.1
  have ps := stop_pred p α.val r T n
  have fs := stop_fin P ha r T H n
  obtain ⟨U,hu⟩ := Tail.jump_exists c D ps MeasurableSet.univ fs
  obtain ⟨V,hv⟩ := Tail.jump_exists basis D (heat_pred ps T) MeasurableSet.univ (heat_fin ha fs)
  have eh : ∀ᵐ ω ∂P, ∀ᵐ z ∂strip r (cap α.val r T H n ω), M T ω z = V T ω z := by
    apply output_agree
    intro z B hB
    have hp := heat_pred ps T
    have hf := heat_fin ha fs
    have hv' := hv
    rw [clip_heat] at hp hf hv'
    have e := jump_agreement (τ:=fun ω => (cap α.val r T H n ω : WithTop ℝ≥0))
      (past_heat hB T H) (heat_pred p T) (heat_fin ha f) hp hf k hv'
    exact e.mono fun ω h hl => h (WithTop.coe_le_coe.mpr hl)
  have mu := Tail.maximum_meas hu.1 hu.2.1 r T
  have mv := Tail.maximum_meas hv.1 hv.2.1 r T
  refine ⟨U,V,?_,mu.add mv,fun G hG => add_max ha (zero_lt_one.trans_le hq) mu
    (hu.moment ps MeasurableSet.univ hG hq hqa)
    (hv.moment (heat_pred ps T) MeasurableSet.univ hG hq hqa)⟩
  filter_upwards [jump_scalar p j hu,hu.zero,hv.zero,eh] with ω hw h0 h1 he
  exact ⟨hw,h0 r le_rfl,h1 r le_rfl,he⟩

end SHEUnified.Group11.Pair
