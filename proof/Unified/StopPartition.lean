import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Gluing deterministic inequalities on countably many initial times.
Only the fibers inside the selected event need to be measurable. -/
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {d : Ω → ℝ≥0} {G : Set Ω}
    {f g : ℝ≥0 → Ω → ℝ≥0∞} {C : ℝ≥0∞}

theorem partition_integral (hd : (range d).Countable)
    (he : ∀ t, MeasurableSet[F t] (G ∩ {ω | d ω = t})) (f : ℝ≥0 → Ω → ℝ≥0∞) :
    (∫⁻ ω in G, f (d ω) ω ∂P) =
      ∑' t : range d, ∫⁻ ω in G ∩ {ω | d ω = t.val}, f t.val ω ∂P := by
  let : Countable (range d) := hd.to_subtype
  let U := fun t : range d ↦ G ∩ {ω | d ω = t.val}
  have hm (t) : MeasurableSet (U t) := F.le _ _ (he t.val)
  have hu : ⋃ t, U t = G := by
    apply Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro ω hω
    exact mem_iUnion.mpr ⟨⟨d ω,mem_range_self ω⟩,hω,rfl⟩
  have hp : Pairwise (Function.onFun Disjoint U) := by
    intro t s hts
    exact disjoint_left.mpr fun ω ht hs ↦ hts
      (Subtype.ext ((show d ω = t.val from ht.2).symm.trans hs.2))
  refine (congrArg (fun A ↦ ∫⁻ ω in A, f (d ω) ω ∂P) hu.symm).trans ?_
  rw [lintegral_iUnion hm hp]
  refine tsum_congr fun t ↦ setLIntegral_congr_fun (hm t) ?_
  intro ω hω
  exact congrArg (fun r ↦ f r ω) (show d ω = t.val from hω.2)

theorem partition_bound (hd : (range d).Countable) (_hg : MeasurableSet G)
    (he : ∀ t, MeasurableSet[F t] (G ∩ {ω | d ω = t}))
    (h : ∀ r A, MeasurableSet[F r] A →
      (∫⁻ ω in A, f r ω ∂P) ≤ C * ∫⁻ ω in A, g r ω ∂P) :
    (∫⁻ ω in G, f (d ω) ω ∂P) ≤ C * ∫⁻ ω in G, g (d ω) ω ∂P := by
  rw [partition_integral hd he f,partition_integral hd he g,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun t ↦ h t.val _ (he _)

theorem partition_meas (hd : (range d).Countable) (_hg : MeasurableSet G)
    (he : ∀ t, MeasurableSet[F t] (G ∩ {ω | d ω = t})) (hf : ∀ r, Measurable (f r)) :
    Measurable (G.indicator fun ω ↦ f (d ω) ω) := by
  let : Countable (range d) := hd.to_subtype
  let U := fun t : range d ↦ G ∩ {ω | d ω = t.val}
  have hm (t : range d) := (hf t.val).indicator (F.le t.val _ (he t.val))
  convert Measurable.iSup hm using 1
  ext ω
  apply le_antisymm
  · refine le_iSup_of_le (⟨d ω,mem_range_self ω⟩ : range d) ?_
    by_cases hw : ω ∈ G <;> simp [hw]
  · apply iSup_le
    intro t
    by_cases hw : ω ∈ U t
    · rw [indicator_of_mem hw,indicator_of_mem hw.1,show d ω = t.val from hw.2]
    · exact (indicator_of_notMem hw _).trans_le bot_le

end Unified.Tail
#print axioms Unified.Tail.partition_bound
#print axioms Unified.Tail.partition_meas
