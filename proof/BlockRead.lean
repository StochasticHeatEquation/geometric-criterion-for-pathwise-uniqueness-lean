import DirectSign

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

def slice (D : SpatialCell) (a b : ℝ≥0) (η : Ω → ℝ) (z : ℝ × Ω × ℝ) :=
  if z.1 ∈ Ioc (a:ℝ) (b:ℝ) then D.carrier.indicator (fun _ => η z.2.1) z.2.2 else 0

theorem grid_reads (W : WhiteNoise P F) (r : GridRep P F) :
    Reads W (r.grid.integral r.data W) (r.grid.productField r.data) := by
  let E := elementarySubspace P F
  let g : E := ⟨r.field,r,rfl⟩
  refine ⟨Submodule.inclusion E.le_topologicalClosure g,?_,
      (r.grid.field_memLp r.data).coeFn_toLp.symm⟩
  rw [closureIntegral_elementary W g]
  have h : elementaryIntegral W g = r.value W :=
    GridRep.value_congr W (representative_spec g)
  rw [h]
  exact (r.grid.memLp_integral r.data W).coeFn_toLp.symm

theorem slice_reads (W : WhiteNoise P F) (D : SpatialCell) {a b : ℝ≥0} (hab : a ≤ b)
    {η : Ω → ℝ} (hm : Measurable[F a] η) (hi : MemLp η 2 P) :
    Reads W (fun ω => η ω * W.value (D.rectangle a b) ω) (slice D a b η) := by
  let G : ElementaryGrid 1 := ⟨fun _ => a, fun _ => b, fun _ => hab, by
    intro i j hij
    exact False.elim ((lt_irrefl i) (Subsingleton.elim j i ▸ hij))⟩
  let r : GridRep P F := ⟨1,G,fun _ => ⟨1,fun _ => D,fun _ => η,fun _ => hm,fun _ => hi⟩⟩
  refine reads_congr (grid_reads W r) (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
  · simp [r,G,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral]
  · classical
    by_cases ht : z.1 ∈ Ioc (a:ℝ) (b:ℝ) <;> by_cases hd : z.2.2 ∈ D.carrier <;>
      simp [slice,r,G,ElementaryGrid.productField,ElementaryGrid.field,ElementarySlab.spatial,
        indicator,ht,hd]

theorem noise_diff (W : WhiteNoise P F) (M : Model (sites n)) (i : sites n)
    {a b : ℝ≥0} (hab : a ≤ b) :
    (fun ω => brownian W M i b ω - brownian W M i a ω) =ᵐ[P]
      (fun ω => W.value ((spatial M i).rectangle a b) ω / Real.sqrt M.l) := by
  filter_upwards [brownian_ae W M i b,brownian_ae W M i a,
      W.rectangle_split_ae (spatial M i) (s:=0) bot_le hab] with ω ht hs h
  change W.value (DotCM.Cells.cell M i 0 b) ω =
    W.value (DotCM.Cells.cell M i 0 a) ω + W.value ((spatial M i).rectangle a b) ω at h
  rw [← ht,← hs,h,add_div,add_sub_cancel_left]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.grid_reads
#print axioms Unified.Theory12.DC30.grid_reads
#check Unified.Theory12.DC30.slice_reads
#print axioms Unified.Theory12.DC30.slice_reads
#check Unified.Theory12.DC30.noise_diff
#print axioms Unified.Theory12.DC30.noise_diff
