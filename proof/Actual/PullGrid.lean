import Actual.PullPaths
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Retains P F Q G p)

def Retains.slab {s : ℝ≥0} (u : ElementarySlab P F s) : ElementarySlab Q G s where
  count := u.count
  cell := u.cell
  coeff i := u.coeff i ∘ p
  measurable i := (u.measurable i).comp (h.atTime s)
  squareIntegrable i := (u.squareIntegrable i).comp_measurePreserving h.law

def Retains.grid (r : GridRep P F) : GridRep Q G where
  count := r.count
  grid := r.grid
  data i := h.slab (r.data i)

include h

omit [IsProbabilityMeasure P] in
theorem Retains.product :
    MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.map p (id : ℝ → ℝ)))
      (volume.prod (Q.prod volume)) (volume.prod (P.prod volume)) :=
  (MeasurePreserving.id _).prod (h.law.prod (MeasurePreserving.id _))

theorem Retains.gridField (r : GridRep P F) :
    Lp.compMeasurePreserving _ h.product r.field = (h.grid r).field := by
  rfl

variable {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (he : ∀ A, V.value A = W.value A ∘ p)
include he

theorem Retains.gridValue (r : GridRep P F) :
    Lp.compMeasurePreserving p h.law (r.value W) = (h.grid r).value V := by
  unfold GridRep.value ElementaryGrid.integralClass
  rw [Lp.toLp_compMeasurePreserving]
  apply MemLp.toLp_congr
  filter_upwards with z
  simp only [Function.comp_apply,ElementaryGrid.integral,ElementarySlab.integral,
    blockIntegral,Retains.grid,Retains.slab,he]
  rfl

end SHEClosed.Actual.Inclusion
