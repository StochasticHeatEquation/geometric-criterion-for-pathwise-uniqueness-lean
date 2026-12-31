import Actual.Local
import Unified.ConvMild
import Unified.ConvWalsh
import Unified.ConvStable
import Mathlib.MeasureTheory.Function.Holder

/-! Strict pre-stop restriction. Space is the zero-extension model for the slab.
All stochastic comparisons are in the given filtration. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Conv SHEClosed.Actual
open scoped NNReal ENNReal Unified.Conv
namespace SHEG14.Restrict

abbrev Plane := ℝ × ℝ
abbrev Reader := Space →L[ℝ] Space
def strip (d : ℝ≥0) : Set Plane := Ioo (0:ℝ) d ×ˢ univ
def Cut (d : ℝ≥0) (w : Plane → ℝ) (A : Reader) :=
  ∀ f : Space, ⇑(A f) =ᵐ[volume] fun z => (strip d).indicator w z * f z

theorem make_cut (d : ℝ≥0) (w : Plane → ℝ) (hw : Measurable w)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip d, |w z| ≤ C) :
    ∃ A, Cut d w A := by
  obtain ⟨C, hC, h⟩ := hb
  have hm : MeasurableSet (strip d) := measurableSet_Ioo.prod MeasurableSet.univ
  have hl : MemLp ((strip d).indicator w) ∞ volume := by
    apply memLp_top_of_bound (hw.indicator hm).aestronglyMeasurable C
    filter_upwards with z
    by_cases hz : z ∈ strip d
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      exact h z hz
    · simpa only [indicator_of_notMem hz, norm_zero] using hC
  refine ⟨(ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 (hl.toLp _), ?_⟩
  intro f
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hl.toLp _) f).trans ?_
  filter_upwards [hl.coeFn_toLp] with z hz
  rw [hz]
  rfl

variable {Ω : Type*} {τ : Ω → ℝ≥0} {w : Plane → ℝ} {T d : ℝ≥0}
  {H K : ℝ≥0 → Ω → ℝ → Space} {A B : Reader}

def Match (T : ℝ≥0) (τ : Ω → ℝ≥0) (w : Plane → ℝ)
    (H K : ℝ≥0 → Ω → ℝ → Space) :=
  ∀ s : ℝ≥0, 0 < s → s ≤ T → ∀ ω y, ∀ᵐ z : Plane ∂volume, z ∈ strip T →
    (z.1 ≤ (s:ℝ) → H s ω y z = 0) ∧
    K s ω y z = if s ≤ τ ω then w z * H s ω y z else 0

def Before (τ : Ω → ℝ≥0) (w : Plane → ℝ) (u v : Ω → Space) (ω : Ω) : Prop :=
  ∀ᵐ z : Plane ∂volume, z ∈ strip (τ ω) → v ω z = w z * u ω z

def BoundedEarly (T : ℝ≥0) (w : Plane → ℝ) :=
  ∀ d : ℝ≥0, 0 < d → d < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip d, |w z| ≤ C

def Agree (T d : ℝ≥0) (τ : Ω → ℝ≥0) (A B : Reader)
    (H K : ℝ≥0 → Ω → ℝ → Space) :=
  ∀ (s : ℝ≥0) ω y, 0 < s → s ≤ T →
    (s : WithTop ℝ≥0) ≤ SHEClosed.Actual.extend (fun ξ => (τ ξ : WithTop ℝ≥0)) d ω →
    A (H s ω y) = B (K s ω y)

theorem agree (h : Match T τ w H K) (hd : d < T)
    (a : Cut d w A) (b : Cut d (fun _ => 1) B) : Agree T d τ A B H K := by
  intro s ω y hs ht he
  apply Lp.ext
  filter_upwards [a (H s ω y), b (K s ω y), h s hs ht ω y] with z ha hb hz
  rw [ha, hb]
  by_cases hz' : z ∈ strip d
  · have hdt : (d:ℝ) < T := hd
    obtain ⟨hc, hk⟩ := hz ⟨⟨hz'.1.1, hz'.1.2.trans hdt⟩, trivial⟩
    rw [indicator_of_mem hz', indicator_of_mem hz', one_mul, hk]
    split_ifs with hst
    · rfl
    have hle : d ≤ τ ω := by
      by_contra! hh
      have hh' : (τ ω : WithTop ℝ≥0) < d := WithTop.coe_lt_coe.mpr hh
      rw [SHEClosed.Actual.extend, if_pos hh'] at he
      exact hst (WithTop.coe_le_coe.mp he)
    have hs' : (d:ℝ) < s := hle.trans_lt (lt_of_not_ge hst)
    rw [hc (hz'.1.2.trans hs').le, mul_zero]
  · simp [hz']

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {ι κ : Type*} {b : HilbertBasis ι ℝ Space} {e : HilbertBasis κ ℝ Space}
  {W : WhiteNoise P F} {α : Stable.Index} {L : Stable.MarkedPRM α P F}
  {M N : ℝ≥0 → Ω → Space}

def ReadsAt (P : Measure Ω) (T d : ℝ≥0) (τ : Ω → ℝ≥0)
    (A B : Reader) (M N : ℝ≥0 → Ω → Space) :=
  ∀ᵐ ω ∂P, d ≤ τ ω → A (M T ω) = B (N T ω)

theorem walsh_read (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hp : Agree T d τ A B H K)
    {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {hK : Tail.Pred F K} {hk : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞}
    (j : Tail.Walsh W b hH hf M) (l : Tail.Walsh W e hK hk N) :
    ReadsAt P T d τ A B M N := by
  have hc (v : Space) : ∀ᵐ ω ∂P, d ≤ τ ω →
      inner ℝ v (A (M T ω)) = inner ℝ v (B (N T ω)) := by
    obtain ⟨h, hf', he⟩ := j.scalarize (A.adjoint v)
    obtain ⟨k, hk', ke⟩ := l.scalarize (B.adjoint v)
    have heq := SHEClosed.Actual.white_local W h k hf' hk' (SHEClosed.Actual.extend_stop hτ d) (by
      intro s ω y hs ht
      simp only [ContinuousLinearMap.adjoint_inner_left, Tail.window]
      split_ifs with hst
      · rw [hp s ω y hs hst.2 ht]
      · simp) T
    filter_upwards [he, ke, heq] with ω h₁ h₂ h₃ hz
    have h4 := h₃ (by
      have hle := WithTop.coe_le_coe.mpr hz
      rw [SHEClosed.Actual.extend, if_neg hle.not_gt]
      exact le_top)
    have he' := (h₁ T).trans ((congrArg (Real.sqrt 2 * ·) h4).trans (h₂ T).symm)
    simpa only [ContinuousLinearMap.adjoint_inner_left] using he'
  filter_upwards [ae_all_iff.mpr fun i => hc (Conv.basis i)] with ω h hz
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h i hz]

theorem jump_read (hp : Agree T d τ A B H K)
    (hH : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    (hK : Tail.Pred F K) (hk : ∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞)
    (j : Tail.Jump b L H 0 T univ M) (l : Tail.Jump e L K 0 T univ N) :
    ReadsAt P T d τ A B M N := by
  have hc (v : Space) : ∀ᵐ ω ∂P, d ≤ τ ω →
      inner ℝ v (A (M T ω)) = inner ℝ v (B (N T ω)) := by
    have i := j.scalarize hH MeasurableSet.univ hf (A.adjoint v)
    have k := l.scalarize hK MeasurableSet.univ hk (B.adjoint v)
    filter_upwards [SHEClosed.Actual.jump_local i.isIntegral k.isIntegral] with ω h hz
    specialize h (by
      funext p
      simp only [Stable.markedSlice, ContinuousLinearMap.adjoint_inner_left]
      by_cases ht : p ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc 0 T
      · rw [indicator_of_mem ht, indicator_of_mem ht, hp _ ω _ ht.2.1 ht.2.2
          (by rw [SHEClosed.Actual.extend, if_neg (WithTop.coe_le_coe.mpr hz).not_gt]; exact le_top)]
      rw [indicator_of_notMem ht, indicator_of_notMem ht]) T
    simpa only [ContinuousLinearMap.adjoint_inner_left] using h
  filter_upwards [ae_all_iff.mpr fun i => hc (Conv.basis i)] with ω h hz
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h i hz]

variable {D D' u : Ω → Space}

def Start (P : Measure Ω) (T : ℝ≥0) (w : Plane → ℝ)
    (D D' u : Ω → Space) (M : ℝ≥0 → Ω → Space) :=
  ∀ᵐ ω ∂P, u ω = D ω + M T ω ∧
    ∀ᵐ z : Plane ∂volume, z ∈ strip T → D' ω z = w z * D ω z

theorem exhaust (hτT : ∀ᵐ ω ∂P, τ ω ≤ T)
    (hw : Measurable w) (hb : BoundedEarly T w) (h : Start P T w D D' u M)
    (reads : ∀ d : ℝ≥0, 0 < d → d < T → ∀ A B, Cut d w A →
      Cut d (fun _ => 1) B → ReadsAt P T d τ A B M N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω := by
  have window (q : ℚ) :
      ∀ᵐ ω ∂P, ∀ᵐ z : Plane ∂volume, z ∈ strip (q:ℝ).toNNReal →
        (q:ℝ).toNNReal ≤ τ ω → (q:ℝ).toNNReal < T →
        N T ω z = w z * M T ω z := by
    let d := (q:ℝ).toNNReal
    by_cases hc : 0 < d ∧ d < T
    · obtain ⟨A, ha⟩ := make_cut d w hw (hb d hc.1 hc.2)
      obtain ⟨B, hb'⟩ := make_cut d (fun _ => 1) measurable_const
        ⟨1, zero_le_one, fun _ _ => (abs_one : |(1:ℝ)| = 1).le⟩
      filter_upwards [reads d hc.1 hc.2 A B ha hb'] with ω hr
      filter_upwards [ha (M T ω), hb' (N T ω)] with z h₁ h₂ hz hτ _
      rw [hr hτ] at h₁
      rw [h₂, indicator_of_mem hz, indicator_of_mem hz, one_mul] at h₁
      exact h₁
    · filter_upwards with ω
      filter_upwards with z hz _ hd
      exact (hc ⟨NNReal.coe_pos.mp (hz.1.1.trans hz.1.2), hd⟩).elim
  filter_upwards [hτT, h, ae_all_iff.mpr window] with ω hτ hω hh
  unfold Before
  filter_upwards [hω.2, ae_all_iff.mpr hh, Lp.coeFn_add (D' ω) (N T ω),
    Lp.coeFn_add (D ω) (M T ω)] with z hD he hN hM hz
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hz.1.2
  have hpos : 0 < (q:ℝ) := hz.1.1.trans hq
  have hqt : (q:ℝ).toNNReal < τ ω := NNReal.coe_lt_coe.mp (by
    rw [Real.coe_toNNReal _ hpos.le]
    exact hq')
  have hqz : z ∈ strip (q:ℝ).toNNReal :=
    ⟨⟨hz.1.1, by rw [Real.coe_toNNReal _ hpos.le]; exact hq⟩, trivial⟩
  have hd := hD ⟨⟨hz.1.1, hz.1.2.trans_le (NNReal.coe_le_coe.mpr hτ)⟩, trivial⟩
  rw [hω.1, hN, hM, Pi.add_apply, Pi.add_apply, hd, he q hqz hqt.le (hqt.trans_le hτ), mul_add]

theorem walsh (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (hb : BoundedEarly T w)
    (h : Start P T w D D' u M) (hm : Match T τ w H K)
    {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {hK : Tail.Pred F K} {hk : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞}
    (j : Tail.Walsh W b hH hf M) (l : Tail.Walsh W e hK hk N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω :=
  exhaust hτT hw hb h fun _ _ hd _ _ a c => walsh_read hτ (agree hm hd a c) j l

theorem jump (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (hb : BoundedEarly T w)
    (h : Start P T w D D' u M) (hm : Match T τ w H K)
    (hH : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    (hK : Tail.Pred F K) (hk : ∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞)
    (j : Tail.Jump b L H 0 T univ M) (l : Tail.Jump e L K 0 T univ N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω :=
  exhaust hτT hw hb h fun _ _ hd _ _ a c => jump_read (agree hm hd a c) hH hf hK hk j l

theorem atom_read (T v : ℝ≥0) (z a : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ strip T →
      (a • atom T v z : Space) p = heatKernel (p.1-v) (p.2-z) * a := by
  filter_upwards [Lp.coeFn_smul a (atom T v z),atom_ae T v z] with p hp he hs
  rw [hp,Pi.smul_apply,smul_eq_mul,he]
  by_cases ht : (v:ℝ) < p.1
  · rw [if_pos ⟨ht,hs.1.2⟩,← neg_sub p.2 z,heatKernel_neg,mul_comm]
  · simp [ht,heatKernel,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt ht))]

theorem atom_stop {Ω : Type*} (T : ℝ≥0) (τ : Ω → ℝ≥0) (b : ℝ≥0 → Ω → ℝ → ℝ) :
    Match T τ (fun _ => 1) (fun v ω z => b v ω z • atom T v z)
      (fun v ω z => if v ≤ τ ω then b v ω z • atom T v z else 0) := by
  intro v _ _ ω z
  by_cases h : v ≤ τ ω
  · filter_upwards [atom_read T v z (b v ω z)] with p hp hs
    simp only [if_pos h,one_mul,and_true]
    intro hle
    rw [hp hs]
    simp [heatKernel,not_lt.mpr (sub_nonpos.mpr hle)]
  · filter_upwards [atom_read T v z (b v ω z),Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with p hp hz hs
    rw [if_neg h,if_neg h,hz]
    refine ⟨?_,rfl⟩
    intro hle
    rw [hp hs]
    simp [heatKernel,not_lt.mpr (sub_nonpos.mpr hle)]

end SHEG14.Restrict

namespace Unified.Local16
open SHEG14.Restrict
variable {Ω : Type*} {τ : Ω → ℝ≥0} {w : ℝ × ℝ → ℝ} {T : ℝ≥0}
  {H K : ℝ≥0 → Ω → ℝ → Space}
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {ι κ : Type*} {b : HilbertBasis ι ℝ Space} {e : HilbertBasis κ ℝ Space}
  {W : WhiteNoise P F} {α : Stable.Index} {L : Stable.MarkedPRM α P F}
  {M N : ℝ≥0 → Ω → Space}
variable {D D' u : Ω → Space}

theorem weighted_stop_walsh (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (hb : BoundedEarly T w)
    (h : Start P T w D D' u M) (hm : Match T τ w H K)
    {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {hK : Tail.Pred F K} {hk : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞}
    (j : Tail.Walsh W b hH hf M) (l : Tail.Walsh W e hK hk N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω :=
  SHEG14.Restrict.walsh hτ hτT hw hb h hm j l

theorem weighted_stop_jump (hτT : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (hb : BoundedEarly T w)
    (h : Start P T w D D' u M) (hm : Match T τ w H K)
    (hH : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    (hK : Tail.Pred F K) (hk : ∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞)
    (j : Tail.Jump b L H 0 T univ M) (l : Tail.Jump e L K 0 T univ N) :
    ∀ᵐ ω ∂P, Before τ w u (fun ξ => D' ξ + N T ξ) ω :=
  SHEG14.Restrict.jump hτT hw hb h hm hH hf hK hk j l

end Unified.Local16
