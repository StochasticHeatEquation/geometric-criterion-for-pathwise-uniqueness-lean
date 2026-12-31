import STV8DriverTransfer

/-! Instantiate the inverse transfer with the physical R16 lower edit.
The point identity holds for every configuration and all future sets.
The same stopped measure gives the new test at every physical time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected)
variable {j : Stable.Index} {γ C p₀ : ℝ} {he : 0 < ε}
    {p : Origin (Sample j) K q J}
    {W : Sample j → ℝ} {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State}

variable {reg : Fixed j.val}

variable {hq : 2 < q} {hk : 0 < K}

namespace Opening
variable (z : Positive X p he a A k b p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A) (H : ℝ)

theorem after_edit (p : Origin (Sample j) K q J) (he : 0 < ε) (w : Sample j) :
    ((driver j).N w).restrict (later p.t) =
      ((driver j).N (lowerAt p he w)).restrict (later p.t) := by
  have ml : MeasurableSet (later p.t) := measurableSet_lt measurable_const measurable_fst
  ext B mB
  rw [Measure.restrict_apply mB,Measure.restrict_apply mB]
  symm
  apply (lower j p.t p.x ε (s J) he (s_pos J)).outside (mB.inter ml) _ w
  intro a ha hb
  have h₁ : (a.1:ℝ) ≤ p.t - s J + s J / 2 := ha.1.2
  have h₂ : p.t < a.1 := hb.2
  linarith [s_pos J,NNReal.coe_lt_coe.mpr h₂]

theorem inverse_driver (h : StableTests (driver j) p.t p.ball p.test) :
    StableTests (driver j) z.other.t z.other.ball z.other.test := by
  have tr := z.exchange.stable (after_edit p he) h
  have eq : z.other.test =
      fun v => pullMass (target p he z.cut) (lowerAt p he) (p.test v) :=
    funext (test p (target p he z.cut) (lowerAt p he))
  rw [eq]
  exact tr

theorem physical (h : StableTests (driver j) p.t p.ball p.test)
    (σ : Bool) (c V : ℝ) (me : MeasurableSet ((z.stop sol hA H σ).trial.success c V)) :
    FarPair.OnStable ((z.stop sol hA H σ).trial.label C hq hk (s_pos J) me) (driver j) := by
  cases σ
  · exact z.inverse_driver h
  · exact h

theorem both (ad : Unified.Local16.RootAux.Admissible j.val γ) (R : ℝ)
    (pos : ∀ me : MeasurableSet ((z.pos sol hA H).trial.success (R⁻¹/2) R),
      FarPair.OnStable ((z.pos sol hA H).trial.label C hq hk (s_pos J) me) (driver j))
    (σ : Bool) (c V : ℝ) (me : MeasurableSet ((z.stop sol hA H σ).trial.success c V)) :
    FarPair.OnStable ((z.stop sol hA H σ).trial.label C hq hk (s_pos J) me) (driver j) :=
  z.physical sol hA H (pos (z.measurable sol hA H ad R).1) σ c V me

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.after_edit
#print axioms DS5.RealRows.Sign.Opening.inverse_driver
#print axioms DS5.RealRows.Sign.Opening.physical
#print axioms DS5.RealRows.Sign.Opening.both

