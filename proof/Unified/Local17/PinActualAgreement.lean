/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Agreement.lean. -/
import Unified.Local17.PinActualLocal
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Weighted
open scoped ENNReal NNReal Topology Unified.Conv
noncomputable section
namespace G17Closed.Actual

variable {Ω : Type*} {r c k x q : ℝ} {L : Conv.Space →L[ℝ] Output}
    {B : Output →L[ℝ] Output} {τ : Ω → WithTop ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ → Conv.Space} {T d : ℝ≥0}

def Cut (q : ℝ) (B : Output →L[ℝ] Output) :=
  ∀ v, B v =ᵐ[unitBox] (before q).indicator (fun z => v z)

theorem no_future (hr : 0 < r) (hL : Reads r k x c L) (hB : Cut q B)
    (γ : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ)
    (hs : (r*q).toNNReal < s) :
    B (L (Conv.integrand r.toNNReal γ u s ω y)) = 0 := by
  rw [Conv.integrand,map_smul,map_smul]
  suffices h : B (L (Conv.atom r.toNNReal s y)) = 0 by rw [h,smul_zero]
  apply Lp.ext
  filter_upwards [hB (L (Conv.atom r.toNNReal s y)), hL (Conv.atom r.toNNReal s y),
    atom_pull hr r.toNNReal s y,Lp.coeFn_zero ℝ 2 unitBox] with z h h' ha hz
  rw [h,hz]
  by_cases hq : z ∈ before q
  · have hh : r*z.1 < s := ((mul_lt_mul_of_pos_left (show z.1 < q from hq) hr).trans_le
      (Real.le_coe_toNNReal _)).trans (NNReal.coe_lt_coe.mpr hs)
    rw [indicator_of_mem hq,h']
    by_cases hzc : z ∈ before c
    · rw [indicator_of_mem hzc,ha,ite_eq_right (fun hv => hh.not_ge hv.1.le),zero_div,mul_zero]
      rfl
    rw [indicator_of_notMem hzc]
    rfl
  rw [indicator_of_notMem hq]
  rfl

def past (d : ℝ≥0) (L : Conv.Space →L[ℝ] Output) (B : Output →L[ℝ] Output)
    (H : ℝ≥0 → Ω → ℝ → Conv.Space) :=
  ∀ s ω y, d < s → B (L (H s ω y)) = 0

theorem project_clip (hp : past d L B H) (s : ℝ≥0) (ω : Ω) (y : ℝ)
    (hs : 0 < s) (ht : (s : WithTop ℝ≥0) ≤ extend τ d ω) :
    B (L (H s ω y)) = B (clip τ (fun v ξ z => L (H v ξ z)) s ω y) := by
  by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
  · rw [clip,ite_eq_left ⟨hs,h⟩]
  have hl : (d : WithTop ℝ≥0) ≤ τ ω := by
    by_contra! hh
    unfold extend at ht
    rw [ite_eq_left hh] at ht
    exact h ht
  rw [hp _ _ _ (WithTop.coe_lt_coe.mp (hl.trans_lt (lt_of_not_ge h))),clip,
    ite_eq_right (fun h' => h h'.2),map_zero]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {ι κ : Type*} {b : HilbertBasis ι ℝ Conv.Space} {e : HilbertBasis κ ℝ Output} [Countable κ]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → Output}

theorem white_agreement (hτ : IsStoppingTime F τ) (hp : past d L B H)
    {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞}
    {hK : Tail.Pred F (clip τ (fun v ξ z => L (H v ξ z)))}
    {hk : ∀ᵐ ω ∂P, Tail.clock 2 0 T (clip τ (fun v ξ z => L (H v ξ z))) ω ≠ ∞}
    (j : Tail.Walsh W b hH hf M) (l : Tail.Walsh W e hK hk N) :
    ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω → B (L (M T ω)) = B (N T ω) := by
  have hc (v : Output) : ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ v (B (L (M T ω))) = inner ℝ v (B (N T ω)) := by
    obtain ⟨h,hf',he⟩ := j.scalarize ((B.comp L).adjoint v)
    obtain ⟨k,hk',ke⟩ := l.scalarize (B.adjoint v)
    have heq := white_local W h k hf' hk' (extend_stop hτ d) (by
      intro s ω y hs ht
      simp only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply,Tail.window]
      split_ifs
      · rw [project_clip hp s ω y hs ht]
      simp) T
    filter_upwards [he,ke,heq] with ω h₁ h₂ h₃ hz
    have h4 := h₃ (by rw [extend,ite_eq_right hz.not_gt]; exact le_top)
    have he' := (h₁ T).trans ((congrArg (Real.sqrt 2 * ·) h4).trans (h₂ T).symm)
    simpa only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply] using he'
  filter_upwards [ae_all_iff.mpr fun i => hc (e i)] with ω h hz
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h i hz]

theorem jump_agreement (hp : past d L B H)
    (hH : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 T H ω ≠ ∞)
    (hK : Tail.Pred F (clip τ (fun v ξ z => L (H v ξ z))))
    (hk : ∀ᵐ ω ∂P, Tail.clock α.val 0 T (clip τ (fun v ξ z => L (H v ξ z))) ω ≠ ∞)
    (j : Tail.Jump b D H 0 T univ M)
    (l : Tail.Jump e D (clip τ (fun v ξ z => L (H v ξ z))) 0 T univ N) :
    ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω → B (L (M T ω)) = B (N T ω) := by
  have hc (v : Output) : ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ v (B (L (M T ω))) = inner ℝ v (B (N T ω)) := by
    have i := j.scalarize hH MeasurableSet.univ hf ((B.comp L).adjoint v)
    have k := l.scalarize hK MeasurableSet.univ hk (B.adjoint v)
    filter_upwards [jump_local i.isIntegral k.isIntegral] with ω h hz
    specialize h (by
      funext p
      simp only [Stable.markedSlice,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]
      by_cases ht : p ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc 0 T
      · rw [indicator_of_mem ht,indicator_of_mem ht,project_clip hp _ ω _ ht.2.1
          (by rw [extend,ite_eq_right hz.not_gt]; exact le_top)]
      rw [indicator_of_notMem ht,indicator_of_notMem ht]) T
    simpa only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply] using h
  filter_upwards [ae_all_iff.mpr fun i => hc (e i)] with ω h hz
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h i hz]
end G17Closed.Actual
