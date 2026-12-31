import Unified.Local16.Projection

/-! A predictable level gap. If an earlier value strictly exceeded the
level, the test is switched off. Read the earlier path on a dense set. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}

def clean (Z : ℝ≥0 → Ω → ℝ) (b : ℝ) :=
  {p : ℝ≥0 × Ω | ∀ n : ℕ, denseSeq ℝ≥0 n < p.1 → Z (denseSeq ℝ≥0 n) p.2 ≤ Real.exp b}

def barrier (Z : ℝ≥0 → Ω → ℝ) (b : ℝ) :=
  (clean Z b).indicator (fun p => b - Real.log (upperLeft Z p).toReal)

theorem clean_pred (h : Adapted F Z) (b : ℝ) : MeasurableSet[F.predictable] (clean Z b) := by
  have he : clean Z b = ⋂ n : ℕ, (Ioi (denseSeq ℝ≥0 n) ×ˢ
      {x | Real.exp b < Z (denseSeq ℝ≥0 n) x})ᶜ := by
    ext p
    simp only [clean,mem_ofPred_eq,mem_iInter,mem_compl_iff,mem_prod,mem_Ioi,
      not_and,not_lt]
  rw [he]
  exact MeasurableSet.iInter fun n => (measurableSet_predictable_Ioi_prod (𝓕 := F)
    (i := denseSeq ℝ≥0 n) (measurableSet_lt measurable_const (h _))).compl

theorem barrier_pred (h : Adapted F Z) (b : ℝ) : Measurable[F.predictable] (barrier Z b) :=
  (measurable_const.sub (upperLeft_pred h).ennreal_toReal.log).indicator (clean_pred h b)

omit m in
theorem clean_iff (hc : IsCadlag (fun s => Z s ω)) (b : ℝ) :
    (t,ω) ∈ clean Z b ↔ ∀ s < t, Z s ω ≤ Real.exp b := by
  refine ⟨fun h s hs => ?_,fun h n hn => h _ hn⟩
  by_contra! hlt
  have he := (hc.isRightContinuous s).tendsto.eventually (lt_mem_nhds hlt)
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨_,⟨j,rfl⟩,h₁,h₂⟩ :=
    (denseRange_denseSeq ℝ≥0).exists_between (lt_min hs hv)
  exact not_lt_of_ge (h j (lt_min_iff.mp h₂).1) (hv' ⟨h₁,(lt_min_iff.mp h₂).2⟩)

omit m in
theorem barrier_eq (hc : IsCadlag (fun s => Z s ω)) (b : ℝ) (ht : 0 < t)
    (hp : 0 < Function.leftLim (fun s => Z s ω) t)
    (he : ∀ s < t, Z s ω ≤ Real.exp b) :
    barrier Z b (t,ω) = b - Real.log (Function.leftLim (fun s => Z s ω) t) := by
  rw [barrier,indicator_of_mem ((clean_iff hc b).mpr he),upperLeft_eq hc ht,ENNReal.toReal_ofReal hp.le]

end Unified.Local16
