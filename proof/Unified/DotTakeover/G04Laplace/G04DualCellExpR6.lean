import Unified.DotTakeover.G04Laplace.G04DualPathExpR5
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

/-- Exact additive partition of the original accepted physical mark list. -/
theorem list_loss_split (l : List Hit) (W : Hit → ℝ) {s q : ℝ} (hs : s ≤ q) :
    ((l.filter fun i => decide (i.s ≤ q)).map W).sum =
      ((l.filter fun i => decide (i.s ≤ s)).map W).sum +
      ((l.filter fun i => decide (s < i.s ∧ i.s ≤ q)).map W).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h₁ : i.s ≤ s
    · have h₂ := h₁.trans hs
      have h₃ : ¬ s < i.s := not_lt.mpr h₁
      simp [List.filter_cons,h₁,h₂,h₃,ih]
      ring
    · have h₃ : s < i.s := lt_of_not_ge h₁
      by_cases h₂ : i.s ≤ q
      · simp [List.filter_cons,h₁,h₂,h₃,ih]
        ring
      · simp [List.filter_cons,h₁,h₂,h₃,ih]

variable {α c R : ℝ} {W : Iterate.Family} {u : Profile} {X : ℝ≥0 → Iterate.Space}
    {E s t : ℝ≥0} {μ : Iterate.Space} {l : List Hit}

/-- Increment on one original physical cell, with a crossing jump included
and heat transported to a fixed target even if the dual stops inside the cell.
The test horizon need only exceed the cell endpoint t. -/
theorem Interlaced.weighted_cell_exponential (h : Interlaced W u X E 0 μ l)
    (hw : GlobalLaw α c W) (hR : (t:ℝ) < R)
    (hfuel : fuel α u (slab 0 E) < ∞) (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hc : IsCadlag X) (hs : s ≤ E) (hst : s ≤ t) :
    Real.exp (-weightedPair R f (X (min t E)) (min t E)) =
      Real.exp (-weightedPair R f (X s) s) +
      c * (∫ p in slab s t, Real.exp (-weightedPre X R f p.1) * Mild.heat f (R-p.1) p.2
        ∂(fuel α u).restrict (slab 0 E)) -
      ((l.filter fun i => decide ((s:ℝ) < i.s ∧ i.s ≤ (t:ℝ))).map (weightedJumpLoss X R f)).sum := by
  let η := (fuel α u).restrict (slab 0 E)
  let q := min t E
  have hsq : s ≤ q := le_min hst hs
  have hqE : q ≤ E := min_le_right _ _
  have hqt : q ≤ t := min_le_left _ _
  have hqR : (q:ℝ) < R := (NNReal.coe_le_coe.mpr hqt).trans_lt hR
  have hsR : (s:ℝ) < R := (NNReal.coe_le_coe.mpr hst).trans_lt hR
  have hqexp := h.weighted_prefix_exponential hw hqR hfuel f hfn hc bot_le hqE
  have hsexp := h.weighted_prefix_exponential hw hsR hfuel f hfn hc bot_le hs
  let g : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-weightedPre X R f p.1) * Mild.heat f (R-p.1) p.2
  let : IsFiniteMeasure η := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hg : Measurable g :=
    ((weightedPre_meas X hc R f).comp measurable_fst).neg.exp.mul (heat_test_meas R f)
  have hi : Integrable g η := by
    apply Integrable.of_bound hg.aestronglyMeasurable ‖f‖
    filter_upwards with p
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (weightedPre_bounded X R f hfn p.1)
      (Mild.heat_bound f _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hi_split : (∫ p in slab 0 q, g p ∂η) =
      (∫ p in slab 0 s, g p ∂η) + (∫ p in slab s q, g p ∂η) := by
    have hdis : Disjoint (slab 0 s) (slab s q) :=
      disjoint_left.mpr fun _ ha hb => hb.1.1.not_ge ha.1.2
    rw [slab_split (show (0:ℝ≥0) ≤ s from bot_le) hsq,setIntegral_union hdis (slab_meas _ _) hi.integrableOn hi.integrableOn]
  have he : η.restrict (slab s q) = η.restrict (slab s t) := by
    unfold η
    rw [Measure.restrict_restrict (slab_meas _ _),Measure.restrict_restrict (slab_meas _ _)]
    congr 1
    ext p
    simp only [slab,mem_inter_iff,mem_prod,mem_Ioc,mem_univ,and_true,q,NNReal.coe_min,le_min_iff]
    constructor <;> intro h <;> grind
  have hi_cell : (∫ p in slab s q, g p ∂η) = ∫ p in slab s t, g p ∂η :=
    congrArg (fun ν : Measure (ℝ × ℝ) => ∫ p, g p ∂ν) he
  have hl_split := list_loss_split l (weightedJumpLoss X R f) (NNReal.coe_le_coe.mpr hsq)
  have hl_cell :
      (l.filter fun i => decide ((s:ℝ) < i.s ∧ i.s ≤ (q:ℝ))) =
      (l.filter fun i => decide ((s:ℝ) < i.s ∧ i.s ≤ (t:ℝ))) := by
    apply List.filter_congr
    intro i hi
    have hiE := (h.marks i hi).1.2
    simp only [q,NNReal.coe_min,le_min_iff,hiE,and_true]
  rw [hl_cell] at hl_split
  change _ = Real.exp (-weightedPair R f μ 0) +
    c * (∫ p in slab 0 q, g p ∂η) - _ at hqexp
  change _ = Real.exp (-weightedPair R f μ 0) +
    c * (∫ p in slab 0 s, g p ∂η) - _ at hsexp
  rw [hi_split,hi_cell,hl_split] at hqexp
  change _ = _ + c * (∫ p in slab s t, g p ∂η) - _
  rw [mul_add] at hqexp
  linarith only [hqexp,hsexp]

end G04.Dual.ArcTest
#print axioms G04.Dual.ArcTest.list_loss_split
#print axioms G04.Dual.ArcTest.Interlaced.weighted_cell_exponential
