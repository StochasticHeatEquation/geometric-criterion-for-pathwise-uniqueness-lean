import L08Compact.SignedStableLinear14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : MarkedPRM α P F}
    {a : ℝ≥0 → Ω → ℝ → ℝ} {X Y : Paths.Process Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

def WeakSigned (D : MarkedPRM α P F) (a : ℝ≥0 → Ω → ℝ → ℝ)
    (X Y : Paths.Process Ω) (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) : Prop :=
  ∀ f : ℝ → ℝ, IsTest f →
    ∃ I, Compensated D (testedMark a (fun z => f z.2)) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), pair (X t ω) f - pair (Y t ω) f =
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), (drift X f ω r - drift Y f ω r)) +
        I t ω + sourceTest S (block 0 t f) ω

theorem fixed_right {Z : Clock.Trajectory} (hc : IsCadlag Z) {g : ℝ → ℝ}
    (hg : Continuous g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) (s : ℝ) :
    ContinuousWithinAt (fun t : ℝ => pair (Z t.toNNReal) g) (Ici s) s := by
  have hr : Tendsto (fun t : ℝ => t.toNNReal) (𝓝[≥] s) (𝓝[≥] s.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_real_toNNReal.continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ ht => Real.toNNReal_mono ht)⟩
  have hy := (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous _)).tendsto.comp hr
  exact FiniteMeasure.tendsto_integral_of_continuous_of_norm_le B hg hb hy

theorem fixed_integrable {Z : Clock.Trajectory} (hc : IsCadlag Z) {g : ℝ → ℝ}
    (hg : Continuous g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) (T : ℝ≥0) :
    IntegrableOn (fun t : ℝ => pair (Z t.toNNReal) g) (Ioc 0 (T:ℝ)) volume := by
  obtain ⟨L,hL⟩ := Clock.below_some_level hc T
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hb 0)
  exact integrableOn_of_right_bounded (fun s _ => fixed_right hc hg hb s)
    (B:=B*L) (fun s hs => (Clock.pairing_bound hb _).trans
      (mul_le_mul_of_nonneg_left (hL _ ⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩).le hB))

theorem drift_integrable {Z : Paths.Process Ω} {ω : Ω}
    (hc : IsCadlag (fun t => Z t ω)) {f : ℝ → ℝ} (hf : IsTest f) (T : ℝ≥0) :
    IntegrableOn (drift Z f ω) (Ioc 0 (T:ℝ)) volume := by
  have h := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  obtain ⟨B,hB⟩ := hf.2.deriv.deriv.exists_bound_of_continuous h
  exact fixed_integrable hc h hB T

theorem block_split {s t : ℝ≥0} (hst : s ≤ t) (f : ℝ → ℝ) :
    block 0 s f + block s t f = block 0 t f := by
  ext z
  by_cases h0 : 0 < z.1
  · by_cases hs : z.1 ≤ s
    · simp [block,h0,hs,hs.trans hst,not_lt_of_ge hs]
    · by_cases ht : z.1 ≤ t
      · simp [block,h0,hs,ht,lt_of_not_ge hs]
      · simp [block,h0,hs,ht]
  · have hz : z.1 = 0 := le_antisymm (le_of_not_gt h0) bot_le
    simp [block,hz]

theorem tested_block {I : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}
    (hI : Compensated D (testedMark a (fun z => f z.2)) I) {s t : ℝ≥0} (hst : s ≤ t) :
    Compensated D (testedMark a (block s t f))
      (fun r ω => I (min t r) ω - I (min s r) ω) := by
  have ha := (hI.after s).sub (hI.after t)
  convert ha using 1
  · ext z
    by_cases hs : s < z.2.1
    · by_cases ht : t < z.2.1
      · simp [testedMark,markedSlice,testedCoeff,block,indicator,futureSet,hs,ht,not_le.mpr ht]
      · simp [testedMark,markedSlice,testedCoeff,block,indicator,futureSet,hs,ht,le_of_not_gt ht]
    · have ht := not_lt.mpr ((le_of_not_gt hs).trans hst)
      simp [testedMark,markedSlice,testedCoeff,block,indicator,futureSet,hs,ht]
  · ext r ω
    simp only [Pi.sub_apply]
    ring

theorem stable_operator (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞)
    (hS : Measurable (fun ω => (S ω).toMeasure))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hw : WeakSigned D a X Y S) :
    ∃ J, SignedOperator P X Y 1 J ∧ ∀ f, Good f →
      ∃ I, Compensated D (testedMark a f) I ∧
        (J f =ᵐ[P] fun ω => I 1 ω + sourceTest S f ω) := by
  obtain ⟨J,hJ,hread⟩ := stable_linear S D p hf hS
  refine ⟨J,⟨hJ,?_⟩,hread⟩
  intro s t hst ht f hf'
  obtain ⟨I,hI,hweak⟩ := hw f hf'
  obtain ⟨K,hK,heq⟩ := hread _ (good_block s t hf')
  filter_upwards [hc,hc',hweak,heq,hK.unique (tested_block hI hst)] with ω hω hω' he hJ hIK
  have hix := drift_integrable hω hf' t
  have hiy := drift_integrable hω' hf' t
  have hsub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have hsub' : Ioc (0:ℝ) (s:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst)
  have hxt := hix.mono_set hsub
  have hyt := hiy.mono_set hsub
  have hxs := hix.mono_set hsub'
  have hys := hiy.mono_set hsub'
  refine ⟨hxt,hyt,?_⟩
  have hdt := he t ht
  have hds := he s (hst.trans ht)
  rw [integral_sub hix hiy] at hdt
  rw [integral_sub hxs hys] at hds
  have hu := Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have hx := setIntegral_union (s:=Ioc (0:ℝ) s) (t:=Ioc (s:ℝ) t)
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc hxs hxt
  have hy := setIntegral_union (s:=Ioc (0:ℝ) s) (t:=Ioc (s:ℝ) t)
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc hys hyt
  rw [hu] at hx hy
  have hsrc : sourceTest S (block 0 t f) ω =
      sourceTest S (block 0 s f) ω + sourceTest S (block s t f) ω := by
    rw [← block_split hst f]
    unfold sourceTest
    simp only [Pi.add_apply]
    exact integral_add (source_integrable S (good_block 0 s hf') ω)
      (source_integrable S (good_block s t hf') ω)
  have hK1 := hIK 1
  rw [min_eq_left ht,min_eq_left (hst.trans ht)] at hK1
  rw [hJ,hK1]
  linarith

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.stable_operator
