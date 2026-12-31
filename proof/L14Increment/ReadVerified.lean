import L14Increment.Determine
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
variable {Γ : Type} [l : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
  {q : Γ → Ω} {g : Γ → Source a}

theorem same_measure (D : MarkedPRM a P F)
    (hq : MeasurePreserving q Q P) (hg : MeasurePreserving g Q (sourceLaw a))
    (hc : ∀ᵐ z ∂Q, counts D (q z) = counts (madeDriver a) (g z)) :
    ∀ᵐ z ∂Q, D.N (q z) = (madeDriver a).N (g z) := by
  let E := madeDriver a
  filter_upwards [hc,hq.quasiMeasurePreserving.ae (JumpBoxes.cover D),
    hg.quasiMeasurePreserving.ae (JumpBoxes.cover E),
    hq.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i => D.version (jumpCell a i)),
    hg.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i => E.version (jumpCell a i))]
    with z eq hd he vd ve
  refine Restricted.determine (a:=a) ?_ ?_ hd he
  · intro i
    have e : D.count (jumpCell a i) (q z) = E.count (jumpCell a i) (g z) :=
      congrFun eq (i,none)
    rw [vd i,ve i,e]
  · intro n
    have hw := vd (n,n,n,n)
    rw [Restricted.full_box] at hw
    rw [hw]
    exact ENNReal.natCast_ne_top _

theorem same_raw (D : MarkedPRM a P F) (n : ℕ) {ω : Ω} {v : Source a}
    (he : D.N ω = (madeDriver a).N v) :
    Limit.raw D (row (some a) n).layer ω =
      Limit.raw (madeDriver a) (row (some a) n).layer v := by
  funext j
  unfold Limit.raw Limit.coordinates
  cases Encodable.decode (α:=ℕ × Limit.Node) j with
  | none => rfl
  | some p =>
    obtain ⟨i,c⟩ := p
    dsimp only
    split
    · unfold Limit.trace finiteNoise Driven.observed
      rw [he]
    rfl

theorem read_law (a : Stable.Index) : ReadLaw a := by
  intro Ω m P p F fc fr D n
  let E := madeDriver a
  obtain ⟨Γ,l,Q,pQ,cQ,q,g,hq,hg,hc⟩ :=
    attach (counts_meas D) (counts_meas (madeDriver a)) (counts_law D)
  let X := fun ω => (counts D ω,Limit.raw D (row (some a) n).layer ω)
  have hx : Measurable X := (counts_meas D).prodMk (raw_meas _ _)
  change P.map X = (sourceLaw a).map (anchor a n)
  rw [← hq.map_eq,← hg.map_eq,Measure.map_map hx hq.measurable,
    Measure.map_map (anchor_meas a n) hg.measurable]
  apply Measure.map_congr
  filter_upwards [hc,same_measure D hq hg hc] with z hz he
  exact Prod.ext hz (same_raw D n he)

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.same_measure
#print axioms SHEUnified.L14Increment.Marked.same_raw
#print axioms SHEUnified.L14Increment.Marked.read_law
