import Unified.VisitPair.RescaleWhite
import Unified.VisitPair.RescaleMarked

/- The transformed driver is selected before the starting measure and
the paths. Thus both transformed weak equations use a single W or N. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16 Local17.Zoom
open Local17.Physical (powerIndex)
open Local18.Focus (focus)

variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} {α γ u : ℝ} {T : ℝ≥0}
    {μ ν : State} {X Y : Paths.Process Ω} {v v' : Paths.Field Ω}

namespace Dilation

def driver (d : ClockRoot.Driver P F α) (hT : 0 < T) (x : ℝ) :
    ClockRoot.Driver P (changed F hT) α :=
  match d with
  | .white W => .white (noise W hT x)
  | .marked N => .marked (Jump.scaledPRM N hT x)

theorem focus_real (hu : 0 < u) (k x : ℝ) (μ : State) :
    Local17.Physical.focus u.toNNReal k x μ = focus u k x μ := by
  rw [Real.coe_toNNReal _ hu.le,focus_ident]

omit ms in
theorem process_real (hu : 0 < u) (k x : ℝ) (X : Paths.Process Ω) :
    process u.toNNReal k x X = scaledPath u k x X := by
  funext t ω
  exact focus_real hu k x (X (u.toNNReal*t) ω)

theorem add_real (u k x : ℝ) (μ ν : State) :
    focus u k x (μ+ν) = focus u k x μ + focus u k x ν := by
  simpa only [focus_ident] using focus_add u k x μ ν

variable [F.IsComplete P] [F.IsRightContinuous] {b : Strong.Fixed α} {d : ClockRoot.Driver P F α}

theorem push (hT : 0 < T) (x : ℝ) (p : SchemePath d b.scheme γ μ X v) :
    let k := powerIndex α γ
    SchemePath (driver d hT x) (params b hT k x).scheme γ
      (Local17.Physical.focus T k x μ) (process T k x X) (field T k x v) := by
  cases d with
  | white W => exact white_path (W:=W) (b:=b) (γ:=γ) (μ:=μ) (X:=X) (v:=v) hT x p
  | @marked a N => exact marked_path (N:=N) (b:=b) (γ:=γ) (μ:=μ) (X:=X) (v:=v) hT x p

theorem push_real (hu : 0 < u) (x : ℝ) (p : SchemePath d b.scheme γ μ X v) :
    let k := powerIndex α γ
    let hT := Real.toNNReal_pos.mpr hu
    SchemePath (driver d hT x) (params b hT k x).scheme γ
      (focus u k x μ) (scaledPath u k x X) (field u.toNNReal k x v) := by
  intro k hT
  rw [← focus_real hu,← process_real hu]
  exact push (d:=d) (b:=b) hT x p

/-- No size, support, heat, or nonzero restriction occurs in this equality
of the scaled path data. The same driver and the same coefficient occur
literally on the two sides. -/
theorem pair (hu : 0 < u) (x : ℝ) (p : SchemePath d b.scheme γ (μ+ν) X v)
    (q : SchemePath d b.scheme γ μ Y v') :
    let k := powerIndex α γ
    let hT := Real.toNNReal_pos.mpr hu
    let D := driver d hT x
    let l := params b hT k x
    l.ξ = b.ξ/u^k ∧ l.A = G23.Sampling.zoom u x b.A ∧
    SchemePath D l.scheme γ (focus u k x μ + focus u k x ν)
      (scaledPath u k x X) (field u.toNNReal k x v) ∧
    SchemePath D l.scheme γ (focus u k x μ)
      (scaledPath u k x Y) (field u.toNNReal k x v') := by
  intro k hT D l
  refine ⟨?_,?_,?_,push_real (d:=d) (b:=b) hu x q⟩
  · change b.ξ / (u.toNNReal : ℝ)^k = b.ξ/u^k
    rw [Real.coe_toNNReal _ hu.le]
  · change G23.Sampling.zoom u.toNNReal x b.A = G23.Sampling.zoom u x b.A
    rw [Real.coe_toNNReal _ hu.le]
  · rw [← add_real]
    exact push_real (d:=d) (b:=b) hu x p

end Dilation

variable [F.IsComplete P] [F.IsRightContinuous]

/-- Specialization to the precise condition in ScaleInput.lean. -/
theorem scaled_dynamics (d : ClockRoot.Driver P F α) (b : Strong.Fixed α)
    (γ H C₂ : ℝ) (hu : 0 < u) :
    ScaledDynamics d b γ u (powerIndex α γ) H C₂ := by
  intro x _ μ ν _ _ _ _ X Y v v' p q
  let hT := Real.toNNReal_pos.mpr hu
  let k := powerIndex α γ
  exact ⟨changed F hT,inferInstance,inferInstance,Dilation.driver d hT x,
    Dilation.params b hT k x,field u.toNNReal k x v,field u.toNNReal k x v',
    Dilation.pair (d:=d) (b:=b) hu x p q⟩

end Unified.VisitPair
