import Unified.Local16.Mesh
import Unified.Local16.Census
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Each finite collection of jumps eventually occupies pairwise distinct
mesh cells. The lower bound passes to all atoms by a nonnegative sum. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {s t r u : ℝ≥0} {L : ℝ≥0 → ℝ}

def meshSquare (L : ℝ≥0 → ℝ) (s t : ℝ≥0) (n k : ℕ) :=
  ENNReal.ofReal ((L (mesh s t n (k+1)) - L (mesh s t n k))^2)

def meshSum (L : ℝ≥0 → ℝ) (s t : ℝ≥0) (n : ℕ) :=
  ∑ k ∈ Finset.range (ticks t n), meshSquare L s t n k

theorem cell_sep (hr : r ∈ Ioc s t) (hu : u ∈ Ioc s t) (h : r < u) :
    ∀ᶠ n in atTop, cell r n ≠ cell u n := by
  have he := tendsto_nhds_of_tendsto_nhdsWithin (mesh_limits hu).1
  filter_upwards [he.eventually (lt_mem_nhds h)] with n hn
  intro hc
  have hl := (mesh_cell hr n).1
  rw [hc] at hl
  exact hl.not_ge (le_of_lt hn)

theorem capture_finite {ι : Type*} (S : Finset ι) {θ : ι → ℝ≥0}
    (hi : Function.Injective θ) (hr : ∀ i, θ i ∈ Ioc s t) (hc : IsCadlag L) :
    (∑ i ∈ S, ENNReal.ofReal ((L (θ i) - Function.leftLim L (θ i))^2)) ≤
      liminf (meshSum L s t) atTop := by
  classical
  let k := fun n i => cell (θ i) n
  have hj : ∀ᶠ n in atTop, Set.InjOn (k n) (S : Set ι) := by
    have h (i j : ι) : ∀ᶠ n in atTop, k n i = k n j → i = j := by
      rcases lt_trichotomy (θ i) (θ j) with h|h|h
      · exact (cell_sep (hr i) (hr j) h).mono fun _ h e => (h e).elim
      · exact Eventually.of_forall fun _ _ => hi h
      · exact (cell_sep (hr j) (hr i) h).mono fun _ h e => (h e.symm).elim
    have he : ∀ᶠ n in atTop, ∀ i ∈ S, ∀ j ∈ S, k n i = k n j → i = j :=
      (eventually_all_finset S).mpr (fun i _ => (eventually_all_finset S).mpr fun j _ => h i j)
    exact he.mono fun _ h _ hi _ hj => h _ hi _ hj
  have hl (i) : Tendsto (fun n => meshSquare L s t n (k n i)) atTop
      (𝓝 (ENNReal.ofReal ((L (θ i) - Function.leftLim L (θ i))^2))) := by
    have h₁ := (hc.tendsto_nhdsLT_leftLim _).comp (mesh_limits (hr i)).1
    have h₂ := (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous _)).tendsto.comp
      (mesh_limits (hr i)).2
    exact ENNReal.tendsto_ofReal ((h₂.sub h₁).pow 2)
  have h := tendsto_finsetSum S (fun i _ => hl i)
  refine h.liminf_eq.symm.le.trans (liminf_le_liminf ?_)
  filter_upwards [hj] with n hn
  have hs : S.image (k n) ⊆ Finset.range (ticks t n) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact cell_mem (hr i) n
  have he := Finset.sum_le_sum_of_subset (f := meshSquare L s t n) hs
  rw [Finset.sum_image hn] at he
  exact he

end Unified.Local16
