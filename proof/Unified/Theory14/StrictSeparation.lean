import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Pathwise counting for the outer cover in the strict zoom proof.
Finite indices allow repeated cells. Their intersections need not be disjoint. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} {Γ : Ω → Set ℝ}

/-- The extended diameter handles empty, singleton and unbounded cells. -/
def mesh {J : Type*} (U : J → Set ℝ) := ⨆ j, Metric.ediam (U j)

def cellHit (Γ : Ω → Set ℝ) (U : Set ℝ) : Set Ω :=
  {ω | (Γ ω ∩ U).Nonempty}

open Classical in
def hitIndices {J : Type*} [Fintype J] (Γ : Ω → Set ℝ) (U : J → Set ℝ) (ω : Ω) :=
  Finset.univ.filter fun j => ω ∈ cellHit Γ (U j)

def hitCount {J : Type*} [Fintype J] (Γ : Ω → Set ℝ) (U : J → Set ℝ) (ω : Ω) : ℕ :=
  (hitIndices Γ U ω).card

theorem separated_hits {J : Type*} [Fintype J] {U : J → Set ℝ} {ω : Ω} {s : Finset ℝ}
    (covers : Icc (-2) 2 ⊆ ⋃ j, U j)
    (hs : (s : Set ℝ) ⊆ Γ ω ∩ Ioo (-2) 2)
    (small : mesh U < (s : Set ℝ).einfsep) :
    s.card ≤ hitCount Γ U ω := by
  classical
  have pick (x : ↥s) : ∃ j, x.val ∈ U j :=
    mem_iUnion.mp (covers (Ioo_subset_Icc_self (hs x.property).2))
  choose j hj using pick
  have hm (x : ↥s) : j x ∈ hitIndices Γ U ω :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.val,(hs x.property).1,hj x⟩
  let f : ↥s → ↥(hitIndices Γ U ω) := fun x => ⟨j x,hm x⟩
  have inj : Function.Injective f := by
    intro x y h
    have he : j x = j y := congrArg Subtype.val h
    have hy : y.val ∈ U (j x) := he.symm ▸ hj y
    apply Subtype.ext
    by_contra hn
    exact small.not_ge ((Set.einfsep_le_edist_of_mem (s := (s : Set ℝ))
      x.property y.property hn).trans ((Metric.edist_le_ediam_of_mem (hj x) hy).trans
        (le_iSup (fun k => Metric.ediam (U k)) (j x))))
  simpa only [Fintype.card_coe,hitCount] using Fintype.card_le_of_injective f inj

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {I : (n : ℕ) → ι n → Set ℝ}

/-- The sample and finite selection are fixed before choosing a level.
No event depending on the selected points is integrated. -/
theorem eventually_many_hits
    (covers : ∀ n, Icc (-2) 2 ⊆ ⋃ j, I n j)
    (shrinks : Tendsto (fun n => mesh (I n)) atTop (𝓝 0))
    {ω : Ω} (hi : (Γ ω ∩ Ioo (-2) 2).Infinite) (m : ℕ) :
    ∀ᶠ n in atTop, m ≤ hitCount Γ (I n) ω := by
  obtain ⟨s,hs,he⟩ := hi.exists_subset_card_eq m
  filter_upwards [shrinks.eventually (Iio_mem_nhds s.finite_toSet.einfsep_pos)] with n hn
  exact he.ge.trans (separated_hits (covers n) hs hn)

theorem hitCount_tendsto
    (covers : ∀ n, Icc (-2) 2 ⊆ ⋃ j, I n j)
    (shrinks : Tendsto (fun n => mesh (I n)) atTop (𝓝 0))
    {ω : Ω} (hi : (Γ ω ∩ Ioo (-2) 2).Infinite) :
    Tendsto (fun n => hitCount Γ (I n) ω) atTop atTop :=
  tendsto_atTop.2 (eventually_many_hits covers shrinks hi)

end Unified.Theory14.StrictVisits
