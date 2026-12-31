import QZR9Pairing

/-! Instantiate R9 at the tensor coordinates. The modification at
nonpositive h is on a null set for the restricted scale measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ContDiff
namespace Unified.QuantZoom
open Gen.Par (ac Along Coord)
open Local17.Physical (Law powerIndex)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
universe v

def safe (x : Axes) : Axes := (if 0 < x.1 then x.1 else 1,x.2)
theorem safe_pos (x : Axes) : 0 < (safe x).1 := by
  simp only [safe]
  split <;> positivity

theorem safe_ae : ∀ᵐ x ∂axes, safe x = x := by
  have h : ∀ᵐ x ∂axes, x.1 ∈ Ioo (0:ℝ) 2 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  exact h.mono fun x hx => by simp [safe,hx.1]

variable {α j k τ : ℝ} {Ω : Type v} [m : MeasurableSpace Ω]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Paths.Process Ω}

def atTime (u : Axes × Ω) : ℝ := u.1.2.1
def atScale (u : Axes × Ω) : ℝ := (safe u.1).1
def atCentre (u : Axes × Ω) : ℝ := u.1.2.2
omit m in
theorem atScale_pos (u : Axes × Ω) : 0 < atScale u := safe_pos _

theorem atScale_meas : Measurable (atScale (Ω:=Ω)) := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
    measurable_fst.fst measurable_const


def posAxes : Set Axes := {x | 0 < x.1}

def actualWindow (r : Regime α j k) (D : Gen.Par.PathData Ω) :=
  r.par.windowFor D Prod.snd atTime atScale atCentre atScale_pos

end Unified.QuantZoom
