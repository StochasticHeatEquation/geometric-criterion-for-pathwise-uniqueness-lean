import Unified.DotTakeover.G04Laplace.G04GridForwardReadR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 800000
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {σ : E → WithTop ℝ≥0} {R T : ℝ≥0} {B : Set Ω}

/-- Exact measurable reflected forward step kernel, retaining the original
generator and one deterministic grid state per cell. -/
def gridForwardRead (P : Measure Ω) (Q : Measure E) (B : Set Ω) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (V : Paths.Process E) (σ : E → WithTop ℝ≥0)
    (R T : ℝ≥0) (α j h : ℝ) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  let k := meshIndex T n s.toNNReal
  ∫⁻ ζ in aliveEvent σ (mesh T n k),
    forwardRead P B X u (V (mesh T n k)) R (R-mesh T n k) α j h ((R-s).toNNReal,ζ) ∂Q

theorem gridForward_sum_read (ha : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hu : Paths.PredictableField F.predictable u) (hV : Adapted G V)
    (hT : 0 < T) (hTR : T ≤ R) (n : ℕ) (α j h : ℝ) (hh : 0 < h) :
    (∑ i ∈ Finset.range (n+1), gridForward P Q B X u V σ R (mesh T n) α j h i) =
      ∫⁻ s in Ioc (0:ℝ) (T:ℝ), gridForwardRead P Q B X u V σ R T α j h n s := by
  let g (i : ℕ) (s : ℝ) := ∫⁻ ζ in aliveEvent σ (mesh T n i),
    forwardRead P B X u (V (mesh T n i)) R (R-mesh T n i) α j h ((R-s).toNNReal,ζ) ∂Q
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∫⁻ s in Ioc (mesh T n i:ℝ) (mesh T n (i+1):ℝ), g i s := by
      apply Finset.sum_congr rfl
      intro i hi
      have hst : mesh T n i ≤ mesh T n (i+1) := mesh_mono T n (Nat.le_succ i)
      have htT : mesh T n (i+1) ≤ T :=
        (mesh_mono T n (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq (mesh_end T n)
      exact forward_cell_reflect (B:=B) (A:=aliveEvent σ (mesh T n i)) ha hc hu (V (mesh T n i))
        ((hV _).mono (G.le _) le_rfl) R _ _ hst (htT.trans hTR) α j h hh
    _ = _ := by
      have he := mesh_partition_lintegral (volume : Measure ℝ) (id : ℝ → ℝ) measurable_id hT n g
      exact he

end G04.Dual.Grid
#print axioms G04.Dual.Grid.gridForward_sum_read
