import Unified.TailBasis
import Unified.TailStableFinite

/-! Finite Hilbert projections of a common compensated driver. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Stable
open Unified.Tail
variable {Ω : Type*}

theorem amplitudeClock_eq (a : Index) (H : ℝ≥0 → Ω → ℝ → ℝ) (r T : ℝ≥0) (ω : Ω) :
    amplitudeClock a (fun ω s y ↦ H s ω y) r T ω = Tail.clock a.val r T H ω := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (r:ℝ) (T:ℝ) = Ioc r T := by
    ext s
    simp
  let f := fun s : ℝ ↦ ∫⁻ y, ‖H s.toNNReal ω y‖ₑ ^ a.val
  have hc : (∫⁻ s in Ioc (r:ℝ) (T:ℝ), f s) =
      ∫⁻ s in Ioc r T, f (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
    rw [← he.lintegral_map f, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (r:ℝ) (T:ℝ) ⊆ Ici 0 from
        fun _ hx ↦ r.val_nonneg.trans hx.1.le)]
  simpa only [amplitudeClock,Tail.clock,f,Real.toNNReal_coe] using hc.symm

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {a : Index} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {D : MarkedPRM a P F}
  {r T : ℝ≥0} {S : Set Point} {G : Set Ω} {H : ℝ≥0 → Ω → ℝ → E}

theorem projected_tail (b : HilbertBasis ι ℝ E) (h : Tail.Pred F H) {c : ι → ℝ≥0 → Ω → ℝ}
    (hi : ∀ i, Compensated D (markedSlice (fun ω s y ↦ component b H i s ω y) r T S) (c i))
    (hS : MeasurableSet S) (hG : MeasurableSet[F r] G) (u : Finset ι)
    (T' : ℝ≥0) {ℓ : ℝ} (hl : 0 < ℓ) :
    P (G ∩ {ω | ∃ s ≤ T', ℓ^2 < ∑ i ∈ u, (c i s ω)^2}) ≤
      finiteConstant a * ∫⁻ ω in G, min 1
        (clock a.val r T (project b u H) ω / ENNReal.ofReal (ℓ^a.val)) ∂P := by
  let K := fun (i : u) ω s y ↦ component b H i.val s ω y
  let L := fun s ω y ↦ Real.sqrt (∑ i : u, (K i ω s y)^2)
  have hc (ω) : amplitudeClock a (fun ω s y ↦ L s ω y) r T ω =
      clock a.val r T (project b u H) ω := by
    rw [amplitudeClock_eq]
    apply lintegral_congr
    intro s
    apply lintegral_congr
    intro y
    have hh : L s.toNNReal ω y = ‖project b u H s.toNNReal ω y‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (project b u H s.toNNReal ω y)),
        project_sq,← Finset.sum_finset_coe]
      rfl
    simp only [hh,← ofReal_norm,Real.norm_of_nonneg (norm_nonneg _)]
  have ht := finite_tail K (fun i : u ↦ c i.val) (fun i ↦ component_pred b h i.val)
    (fun i ↦ hi i.val) hS hG T' hl
  have he (s : ℝ≥0) (ω : Ω) : (∑ i : u, (c i.val s ω)^2) = ∑ i ∈ u, (c i s ω)^2 :=
    Finset.sum_finset_coe (fun i ↦ (c i s ω)^2) u
  simp_rw [he] at ht
  simp_rw [← hc]
  exact ht

end Unified.Stable
#print axioms Unified.Stable.projected_tail
