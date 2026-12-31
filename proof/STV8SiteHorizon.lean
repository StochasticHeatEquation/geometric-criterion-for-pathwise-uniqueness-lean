import STV8SiteLink

/-! The full mass is kept through elapsed time two. It agrees with
the full-path gap for every elapsed time simultaneously. The earlier
endpoint of the killed observation is immaterial to these statements. -/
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

namespace Opening
variable (z : Positive X p he a A k b p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A) (H : ℝ)

theorem full_path :
    let u := (z.pos sol hA H).trial
    let n := (z.neg sol hA H).trial
    ∀ᵐ w ∂probLaw j, ∀ r : ℝ≥0,
      u.M (r+p.t) w = gapAt u.cut X p.t (raiseAt p he) id r w ∧
      n.M (r+p.t) w = gapAt n.cut X p.t id (lowerAt p he) r w := by
  let B := target p he z.cut
  let η := lowerAt p he
  let θ := raiseAt p he
  have sw := z.exchange
  filter_upwards [(ae_restrict_iff' ((DS5.Config.F j).le _ _ sw.dst)).mp sw.right]
    with w hw r
  refine ⟨full_gap z.cut θ X p.t w r,?_⟩
  change pullMass B η (full z.cut θ X) (r+p.t) w = gapAt B X p.t id η r w
  by_cases hd : w ∈ B
  · have hc : η w ∈ z.cut := hd.2
    have idw : θ (η w) = w := hw hd
    rw [pullMass,indicator_of_mem hd,full_gap]
    simp only [gapAt,afterCut,indicator_of_mem hc,indicator_of_mem hd,id_eq,idw]
  · simp only [pullMass,gapAt,afterCut,indicator_of_notMem hd,sub_self]

theorem martingales (v : ℝ≥0) :
    Martingale (fun u : Icc p.t v => (z.pos sol hA H).M u.val)
      (interval (DS5.Config.F j) p.t v) (probLaw j) ∧
    Martingale (fun u : Icc p.t v => (z.neg sol hA H).M u.val)
      (interval (DS5.Config.F j) p.t v) (probLaw j) := by
  have c := z.exchange
  have src := marked_amount sol p.t v
  have up := c.symm.mart (Z:=amount X) src
  have low := (identity c.src).mart (Z:=amount X) src
  have m : Martingale (fun u : Icc p.t v => (z.pos sol hA H).M u.val)
      (interval (DS5.Config.F j) p.t v) (probLaw j) := up.sub low
  exact ⟨m,c.mart (Z:=(z.pos sol hA H).M) m⟩

theorem elapsed_two :
    let u := (z.pos sol hA H).trial
    let n := (z.neg sol hA H).trial
    Martingale (fun s : Icc p.t (p.t+2) => u.M s.val)
      (interval (DS5.Config.F j) p.t (p.t+2)) (probLaw j) ∧
    Martingale (fun s : Icc p.t (p.t+2) => n.M s.val)
      (interval (DS5.Config.F j) p.t (p.t+2)) (probLaw j) ∧
    (∀ᵐ w ∂probLaw j, ∀ r : ℝ≥0,
      u.M (r+p.t) w = gapAt u.cut X p.t (raiseAt p he) id r w ∧
      n.M (r+p.t) w = gapAt n.cut X p.t id (lowerAt p he) r w) :=
  ⟨(z.martingales sol hA H (p.t+2)).1,(z.martingales sol hA H (p.t+2)).2,
    z.full_path sol hA H⟩

theorem mass_link :
    let u := (z.pos sol hA H).trial
    let n := (z.neg sol hA H).trial
    n.cut = target p he z.cut ∧
    (∀ᵐ w ∂(probLaw j).restrict u.cut, w ∈
      selected u X (raiseAt p he) p.δ (.marked (driver j)) k b 0) ∧
    (∀ᵐ w ∂probLaw j, 0 < u.w w →
      p₀ ≤ (probLaw j)[u.gate | DS5.Config.F j (p.t-(s J).toNNReal)] w) ∧
    (∀ᵐ w ∂probLaw j, ∀ r : ℝ≥0, r ≤ 2-u.t →
      u.M (r+u.t) w = gapAt u.cut X u.t (raiseAt p he) id r w) ∧
    (∀ᵐ w ∂probLaw j, ∀ r : ℝ≥0, r ≤ 2-n.t →
      n.M (r+n.t) w = gapAt n.cut X n.t id (lowerAt p he) r w) ∧
    Right (probLaw j) u.t 2 u.mass ∧ Right (probLaw j) u.t 2 n.mass ∧
    FixedPull (probLaw j) u.cut (raiseAt p he) u.t 2 n.mass u.mass := by
  have e := z.edits sol hA H
  exact ⟨rfl,z.select sol hA H,z.early,e.exit.matching,e.minusMass,
    e.plusRight,e.minusRight,e.killed⟩

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.mass_link
#print axioms DS5.RealRows.Sign.Opening.elapsed_two

