import Unified.Local17.ShortStop

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Short

open scoped Unified.Conv
open G17Closed.Actual (clip extend extend_stop white_local jump_local)
open G17Closed.Weighted (before)
open ShortRestart (density initialPart)

def Cut (q : ℝ) (B : Conv.Space →L[ℝ] Conv.Space) :=
  ∀ v, B v =ᵐ[volume] (before q).indicator (fun z => v z)


theorem output_cut (q : ℝ) : ∃ B : Conv.Space →L[ℝ] Conv.Space, Cut q B := by
  have hm : MeasurableSet (before q) := measurableSet_lt measurable_fst measurable_const
  have hk : MemLp ((before q).indicator (fun _ => (1:ℝ))) ∞ volume := by
    apply memLp_top_of_bound (measurable_const.indicator hm).aestronglyMeasurable 1
    filter_upwards with z
    by_cases hz : z ∈ before q <;> simp [hz]
  refine ⟨(ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 (hk.toLp _),fun v => ?_⟩
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hk.toLp _) v).trans ?_
  filter_upwards [hk.coeFn_toLp] with z hz
  change hk.toLp _ z * v z = _
  rw [hz]
  by_cases h : z ∈ before q <;> simp [h]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {ι κ : Type*} {b : HilbertBasis ι ℝ Conv.Space} {e : HilbertBasis κ ℝ Conv.Space} [Countable κ]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → Conv.Space}
    {r T d : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {L : Conv.Space →L[ℝ] Conv.Space} {B : Conv.Space →L[ℝ] Conv.Space}
    {H : ℝ≥0 → Ω → ℝ → Conv.Space}

def past (d : ℝ≥0) (L : Conv.Space →L[ℝ] Conv.Space) (B : Conv.Space →L[ℝ] Conv.Space)
    (H : ℝ≥0 → Ω → ℝ → Conv.Space) :=
  ∀ s ω y, d < s → B (L (H s ω y)) = 0

omit m in
theorem project_clip (hp : past d L B H) (s : ℝ≥0) (ω : Ω) (y : ℝ)
    (hs : 0 < s) (ht : (s : WithTop ℝ≥0) ≤ extend τ d ω) :
    B (L (H s ω y)) = B (clip τ (fun v ξ z => L (H v ξ z)) s ω y) := by
  by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
  · rw [clip,ite_eq_left ⟨hs,h⟩]
  have hl : (d : WithTop ℝ≥0) ≤ τ ω := by
    by_contra! hh
    unfold G17Closed.Actual.extend at ht
    rw [ite_eq_left hh] at ht
    exact h ht
  rw [hp _ _ _ (WithTop.coe_lt_coe.mp (hl.trans_lt (lt_of_not_ge h))),clip,
    ite_eq_right (fun h' => h h'.2),map_zero]


omit m [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem no_future {q E : ℝ} (x : ℝ) (hE : 1 ≤ E-(T:ℝ)) (hB : Cut q B)
    (v : Paths.Field Ω) :
    past q.toNNReal (weight x hE) B (Conv.integrand T 1 v) := by
  intro s ω y hs
  rw [Conv.integrand,map_smul,map_smul]
  suffices h : B (weight x hE (Conv.atom T s y)) = 0 by rw [h,smul_zero]
  apply Lp.ext
  filter_upwards [hB (weight x hE (Conv.atom T s y)), weight_atom_ae x hE s y,
    Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with z h ha hz
  rw [h,hz]
  by_cases hq : z ∈ before q
  · have hh := ((show z.1 < q from hq).trans_le (Real.le_coe_toNNReal _)).trans (NNReal.coe_lt_coe.mpr hs)
    rw [indicator_of_mem hq,ha,indicator_of_notMem (show z ∉ window s T from fun hv => hh.not_ge hv.1.1.le)]
    rfl
  rw [indicator_of_notMem hq]
  rfl

theorem white_agreement (hτ : IsStoppingTime F τ) (hp : past d L B H)
    {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞}
    {hK : Tail.Pred F (clip τ (fun v ξ z => L (H v ξ z)))}
    {hk : ∀ᵐ ω ∂P, Tail.clock 2 r T (clip τ (fun v ξ z => L (H v ξ z))) ω ≠ ∞}
    (j : Tail.Walsh W b hH hf M) (l : Tail.Walsh W e hK hk N) :
    ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω → B (L (M T ω)) = B (N T ω) := by
  have hc (v : Conv.Space) : ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω →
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
    have h4 := h₃ (by rw [G17Closed.Actual.extend,ite_eq_right hz.not_gt]; exact le_top)
    have he' := (h₁ T).trans ((congrArg (Real.sqrt 2 * ·) h4).trans (h₂ T).symm)
    simpa only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply] using he'
  filter_upwards [ae_all_iff.mpr fun i => hc (e i)] with ω h hz
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h i hz]

theorem jump_agreement (hp : past d L B H)
    (hH : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock α.val r T H ω ≠ ∞)
    (hK : Tail.Pred F (clip τ (fun v ξ z => L (H v ξ z))))
    (hk : ∀ᵐ ω ∂P, Tail.clock α.val r T (clip τ (fun v ξ z => L (H v ξ z))) ω ≠ ∞)
    (j : Tail.Jump b D H r T univ M)
    (l : Tail.Jump e D (clip τ (fun v ξ z => L (H v ξ z))) r T univ N) :
    ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω → B (L (M T ω)) = B (N T ω) := by
  have hc (v : Conv.Space) : ∀ᵐ ω ∂P, (d : WithTop ℝ≥0) ≤ τ ω →
      inner ℝ v (B (L (M T ω))) = inner ℝ v (B (N T ω)) := by
    have i := j.scalarize hH MeasurableSet.univ hf ((B.comp L).adjoint v)
    have k := l.scalarize hK MeasurableSet.univ hk (B.adjoint v)
    filter_upwards [jump_local i.isIntegral k.isIntegral] with ω h hz
    specialize h (by
      funext p
      simp only [Stable.markedSlice,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]
      by_cases ht : p ∈ (univ : Set Stable.Point) ∩ Prod.fst ⁻¹' Ioc r T
      · rw [indicator_of_mem ht,indicator_of_mem ht,project_clip hp _ ω _ ((show (0:ℝ≥0) ≤ r from bot_le).trans_lt ht.2.1)
          (by rw [G17Closed.Actual.extend,ite_eq_right hz.not_gt]; exact le_top)]
      rw [indicator_of_notMem ht,indicator_of_notMem ht]) T
    simpa only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply] using h
  filter_upwards [ae_all_iff.mpr fun i => hc (e i)] with ω h hz
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h i hz]

variable {a x : ℝ} {n : ℕ} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {J : ℝ≥0 → Ω → ℝ → ℝ}


def Restarted (r T : ℝ≥0) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (M : ℝ≥0 → Ω → Conv.Space) (ω : Ω) :=
  density r T u ω =ᵐ[volume] (initialPart T r (X r ω) + M T ω : Conv.Space)

def Agreement (r T : ℝ≥0) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a x : ℝ) {E : ℝ} (hE : 1 ≤ E-(T:ℝ)) (J : ℝ≥0 → Ω → ℝ → ℝ)
    (n : ℕ) (N : ℝ≥0 → Ω → Conv.Space) (ω : Ω) :=
  ∀ᵐ p ∂strip r (cap a r T J n ω), w E x p * (u p.1.toNNReal ω p.2 : ℝ) =
    (weight x hE (initialPart T r (X r ω)) + N T ω : Conv.Space) p

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem identify {E : ℝ} (hE : 1 ≤ E-(T:ℝ))
    (hm : ∀ᵐ ω ∂P, Restarted r T X u M ω)
    (h : ∀ q : ℚ, ∀ B : Conv.Space →L[ℝ] Conv.Space, Cut q B →
      ∀ᵐ ω ∂P, (q:ℝ).toNNReal ≤ cap a r T J n ω → B (weight x hE (M T ω)) = B (N T ω)) :
    ∀ᵐ ω ∂P, Agreement r T X u a x hE J n N ω := by
  choose A hA using fun q : ℚ => output_cut (q:ℝ)
  filter_upwards [hm,ae_all_iff.mpr (fun q => h q (A q) (hA q))] with ω hw ha
  have hd (q : ℚ) : ∀ᵐ p ∂volume, p.1 < (q:ℝ) → (q:ℝ).toNNReal ≤ cap a r T J n ω →
      N T ω p = weight x hE (M T ω) p := by
    filter_upwards [hA q (weight x hE (M T ω)),hA q (N T ω)] with p h1 h2 hp ht
    rw [ha q ht,indicator_of_mem (show p ∈ before q from hp)] at h1
    rw [indicator_of_mem (show p ∈ before q from hp)] at h2
    exact h2.symm.trans h1

  let I := initialPart T r (X r ω)
  have hm' : strip r (cap a r T J n ω) =
      (volume : Measure (ℝ × ℝ)).restrict (window r (cap a r T J n ω)) := by
    unfold strip window
    rw [Measure.volume_eq_prod ℝ ℝ,Measure.restrict_prod_eq_prod_univ]
  unfold Agreement
  rw [hm']
  apply (ae_restrict_iff' (measurable_window ..)).mpr
  filter_upwards [hw,ae_all_iff.mpr hd,weight_ae x hE (M T ω),
    weight_ae x hE I,Lp.coeFn_add I (M T ω),Lp.coeFn_add (weight x hE I) (N T ω)]
    with p hu hp hl hi hy hz hmem
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hmem.1.2
  have hpt := hmem.1.2.trans_le (NNReal.coe_le_coe.mpr (cap_le a r T J n ω))
  have h0 : p ∈ window 0 T := ⟨⟨r.coe_nonneg.trans_lt hmem.1.1,hpt⟩,trivial⟩
  have he := hp q hq (Real.toNNReal_le_iff_le_coe.mpr hq'.le)
  change density r T u ω p = (I + M T ω : Conv.Space) p at hu
  rw [density,indicator_of_mem (show p ∈ Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ) from
    ⟨hmem.1.1,hpt.le⟩),hy,Pi.add_apply] at hu
  change _ = (weight x hE I + N T ω : Conv.Space) p
  rw [hz,Pi.add_apply,he,hl,hi,indicator_of_mem h0,hu,mul_add]

end Unified.Local17.Short

#check Unified.Local17.Short.Cut
#print axioms Unified.Local17.Short.Cut
#check Unified.Local17.Short.output_cut
#print axioms Unified.Local17.Short.output_cut
#check Unified.Local17.Short.past
#print axioms Unified.Local17.Short.past
#check Unified.Local17.Short.project_clip
#print axioms Unified.Local17.Short.project_clip
#check Unified.Local17.Short.no_future
#print axioms Unified.Local17.Short.no_future
#check Unified.Local17.Short.white_agreement
#print axioms Unified.Local17.Short.white_agreement
#check Unified.Local17.Short.jump_agreement
#print axioms Unified.Local17.Short.jump_agreement
#check Unified.Local17.Short.Restarted
#print axioms Unified.Local17.Short.Restarted
#check Unified.Local17.Short.Agreement
#print axioms Unified.Local17.Short.Agreement
#check Unified.Local17.Short.identify
#print axioms Unified.Local17.Short.identify
