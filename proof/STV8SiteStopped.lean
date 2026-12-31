import STV8SiteHorizon

/-! Entry when the existing R16 positive stopped row is already in
hand. Its exit bound forces the sign of A. We use its weight, cut,
state and backward tests, and compute the unrestricted mass afresh
from the physical paths. No gap identity is assumed. -/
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

theorem bound_nonneg {p : Origin Ω K q J} (r : Stopped P F p H a A) : 0 ≤ A := by
  obtain ⟨w,hn,hb⟩ := ((r.mn p.t ⟨le_rfl,p.time⟩).and r.exitBound).exists
  exact nonneg_of_mul_nonneg_left (show 0 ≤ A * (s J)^a from hn.trans hb)
    (Real.rpow_pos_of_pos (s_pos J) _)

variable (baseRow : Stopped (probLaw j) (DS5.Config.F j) p H a A)
    (inside : baseRow.cut ⊆ (upper j p.t p.x ε (s J) he (s_pos J)).active)
    (sel : ∀ᵐ w ∂(probLaw j).restrict baseRow.cut, w ∈
      selected baseRow.trial X (raiseAt p he) p.δ (.marked (driver j)) k b 0)
    (early : ∀ᵐ w ∂probLaw j, 0 < baseRow.w w →
      p₀ ≤ (probLaw j)[baseRow.trial.gate | DS5.Config.F j (p.t-(s J).toNNReal)] w)
    (dom : ∀ u ∈ Icc p.t 2, p.mass u ≤ᵐ[probLaw j] full baseRow.cut (raiseAt p he) X u)
    (rc : Right (probLaw j) p.t 2 p.mass)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x)

def of_stopped : Positive X p he a A k b p₀ where
  w := baseRow.w
  wm := baseRow.wm
  wb := baseRow.wb
  cut := baseRow.cut
  mc := baseRow.mc
  inside := inside
  good := sel.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  early := early
  dom := dom
  adapted := baseRow.adapted
  localTest := baseRow.localTest
  rc := rc

theorem stopped_edits :
    let z := of_stopped baseRow inside sel early dom rc
    let m := z.pos sol (bound_nonneg baseRow) H
    let n := z.neg sol (bound_nonneg baseRow) H
    m.trial.mass = baseRow.trial.mass ∧ m.trial.X = baseRow.trial.X ∧
    m.trial.cut = baseRow.trial.cut ∧ m.trial.w = baseRow.trial.w ∧
    n.cut = target p he baseRow.cut ∧
    EditsAt m.trial n.trial X (futureArray (driver j)) (raiseAt p he) (lowerAt p he) p.δ b ∧
    (∀ᵐ w ∂(probLaw j).restrict baseRow.cut, ∀ u,
      (z.other.ν u (raiseAt p he w)).toMeasure = (p.ν u w).toMeasure) := by
  let z := of_stopped baseRow inside sel early dom rc
  exact ⟨rfl,rfl,rfl,rfl,rfl,z.edits sol (bound_nonneg baseRow) H,
    (z.paths (H:=H) sol (bound_nonneg baseRow)).mono fun _ h => h.1⟩

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.bound_nonneg
#print axioms DS5.RealRows.Sign.stopped_edits

