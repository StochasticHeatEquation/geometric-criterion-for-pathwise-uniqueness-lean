import TriHeatLift

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

variable {A B : Ω → ArrayR} {φ : ℕ → ℕ}

open scoped Range
scoped instance metricR : MetricSpace ArrayR := TopologicalSpace.metrizableSpaceMetric _

def getFirst (x : RecordSpace) : ArrayR := x.2.1
def getSecond (x : RecordSpace) : ArrayR := x.2.2

def increasing (φ : ℕ → ℕ) (i : ℕ) := φ i + 1

theorem Joint.observation (j : Joint P u V A B Q φ) (s : SchemePath d .power γ μ Z u)
    (q : Approx b h ν u V) {R : RecordSpace → ArrayR} (c : Continuous R) :
    Observation P F (prob Q) (history Q F) (beforeLaw u V A B ∘ φ) (afterLaw Q u A B)
      Prod.fst (increasing φ) R (fun _ => u) (V ∘ φ) (Inclusion.field (old Q) u) (difference Q) := by
  have pu := Group02.RegDensity.pred s
  have xu := Group02.RegDensity.represented s
  have r := retain F j.old_law
  refine ⟨continuous_fst,c,tendsto_atTop_mono (f:=φ) (fun i => Nat.le_succ _) j.strict.tendsto_atTop,
    j.law,fun i => ⟨pu,(q (φ i)).predictable,xu,(q (φ i)).represented pu (Nat.succ_pos _)⟩,
    r.predField pu,display_pred (new_past Q F),r.law.quasiMeasurePreserving.ae xu,?_⟩
  change represents (prob Q) PathSpace.read (addedPath Q) (display (addedPath Q))
  have hv := path_rep (P:=prob Q) (ae_of_all _ (display_valid (new_past Q F)))
  rw [path_display (new_past Q F)] at hv
  exact hv

theorem Joint.amplitude (j : Joint P u V A B Q φ) (h : RootAux.Admissible a γ) (T : ℕ) :
    TendstoInDistribution
      (fun i ω => (beforeLaw u V A B (φ i) ω, (constants h).truncated T (φ i + 1)
        (path u ω,path (V (φ i)) ω))) atTop
      (fun z => (afterLaw Q u A B z, (constants h).amplitude T (path u (old Q z),addedPath Q z)))
      (fun _ => P) (prob Q) :=
by
  have hx := (constants h).joined (E:=RecordSpace) (X:=beforeLaw u V A B ∘ φ)
    (Z:=afterLaw Q u A B) (π:=Prod.fst) (k:=increasing φ) T continuous_fst
    (tendsto_atTop_mono (f:=φ) (fun i => Nat.le_succ _) j.strict.tendsto_atTop) j.law
  exact hx


end SHEUnified.TriHeat
end
