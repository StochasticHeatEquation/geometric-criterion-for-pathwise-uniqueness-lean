import STV8SiteState
import STV8SiteSwitch

/-! Input for a single positive site. Only the L09 selected cut and
the original positive stopped evolution are needed. The full and
killed masses are computed from the paths, including off the cut. -/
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

def raiseAt (p : Origin (Sample j) K q J) (he : 0 < ε) :=
  (upper j p.t p.x ε (s J) he (s_pos J)).transform

def lowerAt (p : Origin (Sample j) K q J) (he : 0 < ε) :=
  (lower j p.t p.x ε (s J) he (s_pos J)).transform

def target (p : Origin (Sample j) K q J) (he : 0 < ε) (S : Set (Sample j)) :=
  image (lower j p.t p.x ε (s J) he (s_pos J)) S

structure Opening (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (p : Origin Ω K q J) (θ : Ω → Ω)
    (active : Set Ω) (a A k b p₀ : ℝ) where
  w : Ω → ℝ
  wm : Measurable[F (p.t - (s J).toNNReal)] w
  wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ (s J)^a
  cut : Set Ω
  mc : MeasurableSet[F p.t] cut
  inside : cut ⊆ active
  good : ∀ᵐ z ∂P.restrict cut,
    0 < w z ∧ X p.t (θ z) = X p.t z + p.δ z ∧
    b * (s J)^a ≤ total (p.δ z) ∧ total (p.δ z) ≤ A * (s J)^a ∧
    Profile p.x k A (s J) (p.δ z) (X p.t z)
  early : ∀ᵐ z ∂P, 0 < w z →
    p₀ ≤ P[cut.indicator (fun _ => (1:ℝ)) |
      F (p.t-(s J).toNNReal)] z
  dom : ∀ u ∈ Icc p.t 2, p.mass u ≤ᵐ[P] full cut θ X u
  adapted : ∀ r ∈ Icc p.t 2, Measurable[F r] (fun w => (p.ν r w).toMeasure)
  localTest : ∀ v ∈ Icc p.t 2, LocalOn P F p.t v (p.test v)
  rc : Right P p.t 2 p.mass

abbrev Positive (X : Paths.Process (Sample j)) (p : Origin (Sample j) K q J)
    (he : 0 < ε) (a A k b p₀ : ℝ) :=
  Opening (probLaw j) (DS5.Config.F j) X p (raiseAt p he)
    (upper j p.t p.x ε (s J) he (s_pos J)).active a A k b p₀

namespace Opening
variable (z : Positive X p he a A k b p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)

theorem exchange : Chart (probLaw j) (DS5.Config.F j) p.t z.cut
    (target p he z.cut) (raiseAt p he) (lowerAt p he) :=
  chart j p.t p.x he (s_pos J) p.tx.1 p.small z.mc z.inside

def pos (H : ℝ) : Stopped (probLaw j) (DS5.Config.F j) p H a A where
  w := z.w
  wm := z.wm
  wb := z.wb
  cut := z.cut
  mc := z.mc
  M := full z.cut (raiseAt p he) X
  mart := full_mart z.exchange (marked_amount sol p.t 2)
  mn := by
    intro u hu
    filter_upwards [z.dom u hu] with w hw
    exact (show 0 ≤ p.mass u w from measureReal_nonneg).trans hw
  exitBound := full_bound (δ:=p.δ) z.mc
    (mul_nonneg hA (Real.rpow_nonneg (s_pos J).le _))
    (z.good.mono fun _ h => ⟨h.2.1,h.2.2.2.1⟩)
  dom := z.dom
  adapted := z.adapted
  localTest := z.localTest

def other := mirror p (target p he z.cut) (lowerAt p he)

def neg (H : ℝ) : Stopped (probLaw j) (DS5.Config.F j) z.other H a A :=
  reflected (z.pos sol hA H) z.exchange

theorem exit (H : ℝ) :
    ExitData (z.pos sol hA H).trial X (raiseAt p he) id p.δ b :=
  ⟨z.good.mono (fun _ h => h.2.1),z.good.mono (fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩),
    ae_of_all _ (fun w r _ => full_gap _ _ _ _ w r)⟩

theorem select (H : ℝ) :
    ∀ᵐ w ∂(probLaw j).restrict z.cut, w ∈ selected (z.pos sol hA H).trial X
      (raiseAt p he) p.δ (.marked (driver j)) k b 0 := by
  filter_upwards [z.good] with w hw
  exact ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2,show |(0:ℝ)| ≤ 0 by simp⟩

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.pos
#print axioms DS5.RealRows.Sign.Opening.neg
#print axioms DS5.RealRows.Sign.Opening.exit
