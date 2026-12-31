import L43L17.PullIntegral
import L43L17.Pull25
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open Unified.Theory07.Killing (s_pos)
open Group17.StableArray (futureArray)
open scoped Classical
variable {reg : Fixed α.val} {D : MarkedPRM α P F} {l : ℝ≥0} {A₀ : ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem relay_ae {m n : ℝ≥0 → Ω → ℝ} (hs : MeasurableSet S)
    (tr : Transport P S θ) {r : ℝ≥0} (he : m r =ᵐ[P] n r) :
    relay S θ m r =ᵐ[P] relay S θ n r := by
  filter_upwards [(ae_restrict_iff' hs).mp (transport_event tr he)] with z hz
  by_cases k : z ∈ S
  · simpa only [relay,indicator_of_mem k] using hz k
  · simp [relay,k]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem relay_right {m : ℝ≥0 → Ω → ℝ}
    (hs : MeasurableSet S) (tr : Transport P S θ) (hc : Right P l T m) :
    Right P l T (relay S θ m) := by
  filter_upwards [(ae_restrict_iff' hs).mp (transport_event tr hc)] with z hz s h
  by_cases k : z ∈ S
  · simpa only [relay,indicator_of_mem k] using hz k s h
  · simp only [relay,indicator_of_notMem k]
    exact continuousWithinAt_const

/-- Transfer the regular readings with the same fixed-image formulas
and martingale transformation already available on the physical chart. -/
def image_versions (V : Versions P F p) (n : Origin Ω K q j)
    (hs : MeasurableSet S) (tr : Transport P S θ)
    (tn : n.t = p.t) (mn : n.mass = relay S θ p.mass)
    (xn : ∀ v, n.test v = relay S θ (p.test v))
    (pull : ∀ v ∈ Icc p.t 2, Martingale
      (fun r : Icc p.t v => relay S θ (V.pairing v) r.val) (interval F p.t v) P) :
    Versions P F n where
  amount := relay S θ V.amount
  pairing := fun v => relay S θ (V.pairing v)
  mass_eq := by
    rw [tn,mn]
    exact fun r hr => relay_ae hs tr (V.mass_eq r hr)
  test_eq := by
    rw [tn]
    intro v hv r hr
    rw [xn v]
    exact relay_ae hs tr (V.test_eq v hv r hr)
  mass_right := by
    rw [tn]; exact relay_right hs tr V.mass_right
  test_right := by
    rw [tn]
    exact fun v hv => relay_right hs tr (V.test_right v hv)
  positive := by
    rw [tn]
    intro v hv
    filter_upwards [(ae_restrict_iff' hs).mp (transport_event tr (V.positive v hv))] with z hz r hr
    by_cases k : z ∈ S
    · simpa only [relay,indicator_of_mem k] using hz k r hr
    · simp [relay,k]
  mart := by rw [tn]; exact pull

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem version_pull {n : Origin Ω K q j} (V : Versions P F p) (W : Versions P F n)
    (tn : n.t = p.t) (tr : Transport P S θ)
    (hf : FixedPull P S θ p.t 2 n.mass p.mass) :
    FixedPull P S θ p.t 2 W.amount V.amount := by
  intro r hr
  have hn : r ∈ Icc n.t 2 := by rwa [tn]
  filter_upwards [transport_event tr (W.mass_eq r hn),hf r hr,ae_restrict_of_ae (V.mass_eq r hr)]
    with z he hu hv
  exact he.trans (hu.trans hv.symm)

end DS5.RealRows.Same43
