import SHEUnified.R3.WindowPath
import SHEUnified.CommonOrder

open MeasureTheory Filter Topology Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D} {T S : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {ω : Ω} {f g : ℤ → ℝ}
    {X U Y V : ℝ≥0 × Ω → ℤ → ℝ}

/-- Two simulations can have different truncation horizons, different
mass barriers and different starting data. Compare up to both horizons
on the untruncated input record, ignoring all later points. -/
theorem trace_order (hx : SafeTrace L T N f X U ω) (hy : SafeTrace L S N g Y V ω)
    (simple : InjOn time (points D (positive N) ω)) (hfg : ∀ i ∈ D, f i ≤ g i)
    (r : ℝ≥0) (ht : r ≤ T) (hs : r ≤ S) (i : ℤ) (hi : i ∈ D) :
    X (r,ω) i ≤ Y (r,ω) i := by
  have fg : pack D f ≤ pack D g := fun j =>
    Real.toNNReal_le_toNNReal (hfg (coord j) (D.orderIsoOfFin rfl j).property)
  have lx := NNReal.coe_le_coe.mpr ht
  have ly := NNReal.coe_le_coe.mpr hs
  have le : sample D X ω (r : ℝ) ≤ sample D Y ω (r : ℝ) :=
    ordered_terminal
      ((interlaces_prefix hx.path lx).path (SHEUnified.accepted_prefix hx.finite lx))
      ((interlaces_prefix hy.path ly).path (SHEUnified.accepted_prefix hy.finite ly))
      r.coe_nonneg fg (Subset.refl _) simple
  have le' : pack D (X (r,ω)) ≤ pack D (Y (r,ω)) := by
    simpa only [sample,Real.toNNReal_coe] using le
  let j : ↥D := ⟨i,hi⟩
  have hj := NNReal.coe_le_coe.mpr (le' (site j))
  rw [pack_site (hx.pos r ht) j,pack_site (hy.pos r hs) j] at hj
  exact hj

/-- With equal starts the entire overlap agrees, including the left state
at its positive endpoint. No continuity is asserted across a jump. -/
theorem trace_agreement (hx : SafeTrace L T N f X U ω) (hy : SafeTrace L S N f Y V ω)
    (simple : InjOn time (points D (positive N) ω)) :
    (∀ r ≤ T, r ≤ S → ∀ i ∈ D, X (r,ω) i = Y (r,ω) i) ∧
    (∀ r ∈ Ioc 0 T, r ≤ S → ∀ i ∈ D, U (r,ω) i = V (r,ω) i) := by
  have post (r) (ht : r ≤ T) (hs : r ≤ S) (i) (hi : i ∈ D) :
      X (r,ω) i = Y (r,ω) i :=
    le_antisymm (trace_order hx hy simple (fun _ _ => le_rfl) r ht hs i hi)
      (trace_order hy hx simple (fun _ _ => le_rfl) r hs ht i hi)
  refine ⟨post,?_⟩
  intro r ht hs i hi
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht.1⟩
  refine tendsto_nhds_unique (hx.left r ht i hi) ((hy.left r ⟨ht.1,hs⟩ i hi).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t h
  have htr : t ≤ r := (show t < r from h).le
  exact (post t (htr.trans ht.2) (htr.trans hs) i hi).symm

end SHEUnified.R3
