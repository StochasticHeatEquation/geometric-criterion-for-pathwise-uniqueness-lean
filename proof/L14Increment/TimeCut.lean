import L14Increment.WindowCut
import Actual.FutureWindows
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Marked
open Unified.Couple
variable {Y : Ω → Source a} {C : Ω → Counts}

theorem rational_time {t u : ℝ≥0} (h : t < u) :
    ∃ r : ℚ, t < (r:ℝ).toNNReal ∧ (r:ℝ).toNNReal < u := by
  have e : (t:ℝ) < u := by exact_mod_cast h
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn e
  have pos : (0:ℝ) ≤ r := t.coe_nonneg.trans h₁.le
  have k : ((r:ℝ).toNNReal:ℝ) = r := by simp [Real.coe_toNNReal,pos]
  exact ⟨r,by exact_mod_cast (show (t:ℝ) < ↑(r:ℝ).toNNReal by rwa [k]),
    by exact_mod_cast (show ((r:ℝ).toNNReal:ℝ) < u by rwa [k])⟩

theorem past_cut (hy : MeasurePreserving Y P (sourceLaw a))
    (hc : C =ᵐ[P] counts (madeDriver a) ∘ Y)
    {t u : ℝ≥0} (htu : t < u)
    (hm : Measurable[H] (firstCounts a u ∘ C))
    (A : Window a) (ha : ∀ z ∈ A.carrier, z.1 ≤ t) :
    Measurable[aug P H] ((madeDriver a).count A ∘ Y) := by
  obtain ⟨r,hr,hr'⟩ := rational_time htu
  refine from_cut hy hc {p | p.1 ≤ (r:ℝ).toNNReal}
    (fun i => (i,some (r,false))) (fun _ => rfl) ?_ A (fun p hp => (ha p hp).trans hr.le)
  intro i
  let j : Early a u := ⟨(i,some (r,false)),fun z hz => le_trans hz.2 hr'.le⟩
  exact (measurable_pi_apply j).comp hm

theorem future_cut (hy : MeasurePreserving Y P (sourceLaw a))
    (hc : C =ᵐ[P] counts (madeDriver a) ∘ Y)
    {t u : ℝ≥0} (htu : t < u)
    (A : Window a) (ha : ∀ z ∈ A.carrier, u < z.1) :
    Measurable[aug P (delayed a C t)] ((madeDriver a).count A ∘ Y) := by
  obtain ⟨r,hr,hr'⟩ := rational_time htu
  refine from_cut hy hc {p | (r:ℝ).toNNReal < p.1}
    (fun i => (i,some (r,true))) (fun _ => rfl) ?_ A (fun p hp => hr'.trans (ha p hp))
  intro i
  let j : Late a (r:ℝ).toNNReal := ⟨(i,some (r,true)),fun z hz => hz.2⟩
  have hm : Measurable[delayed a C t] (lastCounts a (r:ℝ).toNNReal ∘ C) :=
    Measurable.of_comap_le (le_iSup (fun u : Ioi t => fresh a C u) ⟨_,hr⟩)
  exact (measurable_pi_apply j).comp hm

theorem windows (hy : MeasurePreserving Y P (sourceLaw a))
    (hc : C =ᵐ[P] counts (madeDriver a) ∘ Y) (t : ℝ≥0) :
    futureCounts (fun A => (madeDriver a).count A ∘ Y) t ≤ aug P (delayed a C t) := by
  have h : (⨆ u : Ioi t, (futureCounts (madeDriver a).count u).comap Y) ≤
      aug P (delayed a C t) := by
    apply iSup_le
    intro u
    rw [← counts_comap]
    exact iSup_le fun A => (future_cut hy hc u.property A.val A.property).comap_le
  refine (no_buffer (madeDriver a) hy t).trans ?_
  intro S hS
  obtain ⟨T,hT,e⟩ := hS
  obtain ⟨U,hU,k⟩ := h T hT
  exact ⟨U,hU,e.trans k⟩

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.rational_time
#print axioms SHEUnified.L14Increment.Marked.past_cut
#print axioms SHEUnified.L14Increment.Marked.future_cut
#print axioms SHEUnified.L14Increment.Marked.windows
