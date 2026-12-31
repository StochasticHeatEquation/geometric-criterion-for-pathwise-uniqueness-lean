import Unified.TailInterface

/-! Future restriction on the original filtered space. The value of p
off C is immaterial. For a measurable map only defined on C, take its
measurable extension by the identity via MeasurableEmbedding.measurable_extend.
No measurability of p at times before r is required. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotIntegrals.Future
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {C : Set Ω} {p : Ω → Ω}

/-- Domination concerns the pushforward of the restriction only. -/
structure Restriction (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (r T : ℝ≥0) (C : Set Ω) (p : Ω → Ω) : Prop where
  event : MeasurableSet[F r] C
  meas : Measurable p
  dom : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ (P.restrict C).map p ≤ K • P
  past : ∀ s : ℝ≥0, r ≤ s → s ≤ T → ∀ A : Set Ω,
    MeasurableSet[F s] A → MeasurableSet[F s] (C ∩ p ⁻¹' A)

theorem Restriction.pull_ae (R : Restriction P F r T C p) {A : Ω → Prop}
    (ha : ∀ᵐ ω ∂P, A ω) : ∀ᵐ ω ∂P, ω ∈ C → A (p ω) := by
  obtain ⟨K,_,hd⟩ := R.dom
  exact (ae_restrict_iff' (F.le r _ R.event)).mp
    (ae_of_ae_map R.meas.aemeasurable (ae_mono hd (Measure.ae_smul_measure ha K)))

open Classical in
def move (r T : ℝ≥0) (C : Set Ω) (p : Ω → Ω) (z : ℝ≥0 × Ω) : ℝ≥0 × Ω :=
  if z ∈ Ioc r T ×ˢ C then (z.1,p z.2) else z

theorem Restriction.move_meas (R : Restriction P F r T C p) :
    Measurable[F.predictable,F.predictable] (move r T C p) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let W := Ioc r T ×ˢ C
  have hw : MeasurableSet W := measurableSet_predictable_Ioc_prod r T R.event
  have split (A : Set (ℝ≥0 × Ω)) :
      move r T C p ⁻¹' A = (W ∩ (fun z : ℝ≥0 × Ω => (z.1,p z.2)) ⁻¹' A) ∪ (Wᶜ ∩ A) := by
    ext z
    by_cases hz : z ∈ Ioc r T ×ˢ C <;> simp only [move,W,mem_preimage,mem_union,
      mem_inter_iff,mem_compl_iff,hz] <;> simp
  apply @measurable_generateFrom _ _ F.predictable
  rintro _ (⟨A,hA,rfl⟩|⟨s,A,hA,rfl⟩)
  · rw [split]
    refine MeasurableSet.union ?_ (hw.compl.inter (measurableSet_predictable_singleton_bot_prod hA))
    have hz : W ∩ (fun z : ℝ≥0 × Ω => (z.1,p z.2)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have h : z.1 = ⊥ := hz.2.1
      exact (not_lt_of_ge (h.le.trans bot_le)) hz.1.1.1
    rw [hz]
    exact MeasurableSet.empty
  · rw [split]
    refine MeasurableSet.union ?_ (hw.compl.inter (measurableSet_predictable_Ioi_prod hA))
    have he : W ∩ (fun z : ℝ≥0 × Ω => (z.1,p z.2)) ⁻¹' (Ioi s ×ˢ A) =
        Ioc (max r s) T ×ˢ (C ∩ p ⁻¹' A) := by
      ext z
      simp only [W,mem_inter_iff,mem_prod,mem_preimage,mem_Ioc,mem_Ioi,max_lt_iff]
      tauto
    rw [he]
    by_cases ht : max r s ≤ T
    · exact measurableSet_predictable_Ioc_prod _ _
        (R.past _ (le_max_left ..) ht A (F.mono (le_max_right r s) _ hA))
    · rw [Ioc_eq_empty_of_le (le_of_not_ge ht),empty_prod]
      exact MeasurableSet.empty

variable {E : Type*} [NormedAddCommGroup E] {H : ℝ≥0 → Ω → ℝ → E}

def pulled (r T : ℝ≥0) (C : Set Ω) (p : Ω → Ω) (H : ℝ≥0 → Ω → ℝ → E) :=
  mask C (window r T (fun s ω y => H s (p ω) y))

theorem pulled_in (H : ℝ≥0 → Ω → ℝ → E) {ω : Ω} (hc : ω ∈ C)
    {s : ℝ≥0} (hs : s ∈ Ioc r T) (y : ℝ) :
    pulled r T C p H s ω y = H s (p ω) y := by
  simp [pulled,mask,window,hc,hs]

theorem pulled_out (H : ℝ≥0 → Ω → ℝ → E) {ω : Ω} (hc : ω ∉ C)
    (s : ℝ≥0) (y : ℝ) : pulled r T C p H s ω y = 0 := by
  simp [pulled,mask,hc]

theorem Restriction.pred [MeasurableSpace E] (R : Restriction P F r T C p) (h : Pred F H) :
    Pred F (pulled r T C p H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let Y := fun s ω y => H (move r T C p (s,ω)).1 (move r T C p (s,ω)).2 y
  have hy : Pred F Y := Measurable.comp h (R.move_meas.prodMap (measurable_id (α:=ℝ)))
  have he : pulled r T C p H = mask C (window r T Y) := by
    funext s ω y
    by_cases hw : ω ∈ C
    · by_cases hs : s ∈ Ioc r T <;> simp [pulled,mask,window,Y,move,hw,hs]
    · simp [pulled,mask,hw]
  rw [he]
  exact hy.mask_window R.event T

theorem clock_pull {a : ℝ} (ha : 0 < a) (r T : ℝ≥0) (C : Set Ω)
    (p : Ω → Ω) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    clock a r T (pulled r T C p H) ω = C.indicator (clock a r T H ∘ p) ω := by
  by_cases hw : ω ∈ C
  · rw [indicator_of_mem hw,Function.comp_apply,clock,clock]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s.toNNReal ∈ Ioc r T :=
      ⟨Real.lt_toNNReal_iff_coe_lt.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    exact lintegral_congr fun y => by rw [pulled_in H hw hs' y]
  · simp [clock,pulled,mask,hw,ENNReal.zero_rpow_of_pos ha]

theorem Restriction.finite (R : Restriction P F r T C p) {a : ℝ} (ha : 0 < a)
    (hf : ∀ᵐ ω ∂P, clock a r T H ω ≠ ∞) :
    ∀ᵐ ω ∂P, clock a r T (pulled r T C p H) ω ≠ ∞ := by
  filter_upwards [R.pull_ae hf] with ω hw
  rw [clock_pull ha]
  by_cases hc : ω ∈ C <;> simp [hc,hw]

end DotIntegrals.Future
end
