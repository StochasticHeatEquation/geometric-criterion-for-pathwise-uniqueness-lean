import Actual.PullWhite
import Actual.PullStable
import Actual.ReadingsLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
open Tight.Series TopologicalSpace
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Y : Paths.Process Ω} {v : Paths.Field Ω} {ν : FiniteMeasure ℝ}

def Ordered (X Y : Paths.Process Ω) (ω : Ω) :=
  ∀ t : ℝ≥0, (X t ω).toMeasure ≤ (Y t ω).toMeasure

omit m in
theorem ordered_iff (ω : Ω) : Ordered X Y ω ↔
    ∀ t : ℝ≥0, ∀ C : Set ℝ, MeasurableSet C →
      (X t ω).toMeasure C ≤ (Y t ω).toMeasure C :=
  forall_congr' fun _ => Measure.le_iff

omit m in
theorem dense_order {x y : ℝ≥0 → FiniteMeasure ℝ} (hx : IsCadlag x) (hy : IsCadlag y)
    (h : ∀ n, (x (denseSeq ℝ≥0 n)).toMeasure ≤ (y (denseSeq ℝ≥0 n)).toMeasure)
    (t : ℝ≥0) : (x t).toMeasure ≤ (y t).toMeasure := by
  refine measure_order_closed.mem_of_frequently_of_tendsto ?_
    ((hx.isRightContinuous t).prodMk_nhds (hy.isRightContinuous t))
  intro he
  obtain ⟨d,htd,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr htd)
  exact hd hn (h n)

theorem order_from_fixed (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ht : ∀ t, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure) :
    ∀ᵐ ω ∂P, Ordered X Y ω := by
  filter_upwards [hx.cadlag,hy.cadlag,ae_all_iff.mpr fun n => ht (denseSeq ℝ≥0 n)]
    with ω hX hY h
  exact dense_order hX hY h

theorem reflect_order (hq : MeasurePreserving p Q P)
    (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ht : ∀ᵐ z ∂Q, Ordered (process p X) (process p Y) z) :
    ∀ᵐ ω ∂P, Ordered X Y ω := by
  apply order_from_fixed hx hy
  intro t
  have hm : Measurable (fun ω => (X t ω,Y t ω)) :=
    ((hx.adapted t).mono (F.le _) le_rfl).prodMk ((hy.adapted t).mono (F.le _) le_rfl)
  have h : MeasurableSet {ω | (X t ω).toMeasure ≤ (Y t ω).toMeasure} :=
    hm measure_order_closed.measurableSet
  rw [← hq.map_eq]
  exact (ae_map_iff hq.measurable.aemeasurable h).mpr (ht.mono fun _ hz => hz t)

theorem antisymm_order (h : ∀ᵐ ω ∂P, Ordered X Y ω) (g : ∀ᵐ ω ∂P, Ordered Y X ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [h,g] with ω hω gω t
  exact FiniteMeasure.toMeasure_injective (le_antisymm (hω t) (gω t))

end SHEClosed.Actual.Inclusion
