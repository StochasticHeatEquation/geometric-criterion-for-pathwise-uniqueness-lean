import KilledWhiteRun45
import L43.WhiteMass

/-! Reuse the given free solution in each fixed-domain comparison.
The right states are identified by uniqueness on the shifted W.
There is no requirement to choose matching pairs of representatives. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


theorem valid_line45 : ValidDomain none := by
  intro I h
  cases h

def WhiteInput45 (W : WhiteNoise P F) (z : Stage) (c v : ℝ≥0 → Ω → ℝ → ℝ)
    (Y : ℝ≥0 → Law Ω) :=
  ∃ hI : ValidDomain (some z.domain),
    (∀ k, DensityComparison (SpatialInput.sequence (Shift.white W z.cut) z.length k)
      hI valid_line45 (onD (spatialDomain (some z.domain)) (later z.cut c))
      (onD (spatialDomain none) (later z.cut c))) ∧
    equation (Shift.white W z.cut) z.length valid_line45 (Y z.cut)
      (noneInserted (restart F z.cut)) (later z.cut c) (later z.cut v) ∧
    states (Shift.white W z.cut) z.length valid_line45 (Y z.cut)
      (noneInserted (restart F z.cut)) (later z.cut c) (later z.cut v) (later z.cut Y)

theorem WhiteInput45.restart45 (h : WhiteInput45 W z c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : Adapted F Y) : WhiteRestart45 W z c v Y := by
  obtain ⟨hI,cmp,hv,hy'⟩ := h
  intro η hx ho hs
  have hν : Measurable[restart F z.cut 0] (Y z.cut) := by
    rw [restart,Shift.const,add_zero]
    exact hy z.cut
  let N := noneInserted (restart F z.cut)
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have b : ∀ s ω y, ‖later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  obtain ⟨w,hw⟩ := table_exists (Shift.white W z.cut) z.length hI p hL b hx N
  have sup (O) (s : ℝ≥0) : SupportedAt P O N s := ae_of_all _ fun _ i => Fin.elim0 i
  obtain ⟨ord,Z,B,hZ,hB,meas⟩ := tables (Shift.white W z.cut) hI valid_line45
    (subset_univ _) p hL b cmp hx hν hs
    (ae_of_all _ fun _ => ae_of_all _ fun _ => trivial) ho
    (fun t _ => sup _ t) (fun t _ => sup _ t) (ae_of_all _ fun _ _ _ _ => le_rfl) hw hv
  refine ⟨onD (spatialDomain (some z.domain)) w,Z,hZ.1,
    domain_pred (spatialDomain_meas _) hw.1.pred,strip_order ord,?_,?_,?_⟩
  · intro t ht
    filter_upwards [meas t ht,unique_states p hL b hv hv hB hy' ht] with ω hω he
    rwa [he] at hω
  · filter_upwards [opening hZ p hL b hw.1 hs (sup _ 0)] with ω hω
    simpa [N,openingMass,impulseAt,Finset.univ_eq_empty] using hω
  intro s hs' φ hm hb
  obtain ⟨J,hJ,he⟩ := hZ.formulas p hL b hw.1 hs'.2 (f := φ) ⟨hm,1,hb⟩
  refine ⟨J,hJ,?_⟩
  simpa [N,insertStart,impulseRead,Finset.univ_eq_empty,stableTest,startRead] using he

theorem white_from_stages45 (hp : Plan G r T) (hx : Measurable[F 0] ξ)
    (hy : Adapted F Y) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (inputs : ∀ z ∈ r, WhiteInput45 W z c v Y) :
    ∃ u X, WhiteRun45 W G r T c u v ξ X Y :=
  expanded_white45 hp hx h0 hs (fun z hz => (inputs z hz).restart45 pc hL hc hy)

end Unified.DotTakeover.L44
