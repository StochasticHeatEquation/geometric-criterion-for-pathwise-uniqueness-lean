import KilledRestart45

/-! The only comparison premise is the projected fixed-domain order.
The suffix uses the original terminal horizon, then is restricted to
the next cut. This avoids an additional equation on every prefix. -/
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


def suffix45 (T : ℝ≥0) (z : Stage) : Stage := { z with length := T-z.cut }

def Comparisons45 (W : WhiteNoise P F) (T : ℝ≥0) (z : Stage)
    (c : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∃ hI : ValidDomain (some z.domain),
    ∀ k, DensityComparison (SpatialInput.sequence (Shift.white W z.cut) (T-z.cut) k)
      hI valid_line45 (onD (spatialDomain (some z.domain)) (later z.cut c))
      (onD (spatialDomain none) (later z.cut c))

theorem shorten45 (hz : z.last ≤ T) (g : WhiteRestart45 W (suffix45 T z) c v Y) :
    WhiteRestart45 W z c v Y := by
  have le : z.length ≤ (suffix45 T z).length :=
    le_tsub_of_add_le_left hz
  intro η hx ho hs
  obtain ⟨w,Z,hZ⟩ := g η hx ho hs
  refine ⟨w,Z,hZ.adapted,hZ.pred,?_,fun s h => hZ.measures s (h.trans le),hZ.starts,?_⟩
  · exact hZ.fields.mono fun _ hw => hw.filter_mono (ae_mono (box_mono le _))
  exact fun s h => hZ.reads s ⟨h.1,h.2.trans le⟩

theorem white_suffix45 (hz : z.last ≤ T) (pc : PredictableField F c)
    (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (hv : equation W T valid_line45 ν (noneInserted F) c v)
    (cmp : Comparisons45 W T z c) :
    WhiteInput45 W (suffix45 T z) c v Y := by
  obtain ⟨hI,hcmp⟩ := cmp
  have ht : z.cut + (T-z.cut) = T :=
    add_tsub_cancel_of_le (le_self_add.trans hz)
  have hy' : states W (z.cut+(T-z.cut)) valid_line45 ν (noneInserted F) c v Y := ht.symm ▸ hy
  have hv' : equation W (z.cut+(T-z.cut)) valid_line45 ν (noneInserted F) c v := ht.symm ▸ hv
  exact ⟨hI,hcmp,restart_white_equation45 hy' pc hL hc hv',
    restart_white_states45 hy pc hL hc hv.1 ht.le⟩

theorem white_restart45 (hz : z.last ≤ T) (pc : PredictableField F c)
    (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (hv : equation W T valid_line45 ν (noneInserted F) c v)
    (cmp : Comparisons45 W T z c) :
    WhiteRestart45 W z c v Y :=
  shorten45 hz ((white_suffix45 hz pc hL hc hy hv cmp).restart45 pc hL hc hy.1)

theorem white_from_one45 (hp : Plan G r T) (hx : Measurable[F 0] ξ)
    (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (hv : equation W T valid_line45 ν (noneInserted F) c v)
    (cmp : ∀ z ∈ r, Comparisons45 W T z c) :
    ∃ u X, WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        ∃ A J, Checked45 P F (WhiteRead45 W) G r T c u ξ X A ∧
          Domination45 P F (WhiteRead45 W) T c v ν X Y J) := by
  have hν := opening hy pc hL hc hv.1 (ae_of_all _ fun _ => ae_of_all _ fun _ => trivial)
    (ae_of_all _ fun _ i => Fin.elim0 i)
  have hν0 : under P ξ (Y 0) := by
    filter_upwards [h0,hν] with ω hw he
    rw [he]
    simpa [openingMass,impulseAt,Finset.univ_eq_empty] using hw
  obtain ⟨u,X,g⟩ := expanded_white45 hp hx hν0 hs
    (fun z hz => white_restart45 (hp.le hz) pc hL hc hy hv (cmp z hz))
  refine ⟨u,X,g,g.square (white_square45 hv.1),?_⟩
  intro hi hr
  obtain ⟨A,hA⟩ := g.checked hp pc hi hr
  obtain ⟨J,hJ⟩ := white_dom45 (white_free_mass45 pc hL hc hy hv.1)
    hA.regular g.measures g.fields hr
  exact ⟨A,J,hA,hJ⟩

end Unified.DotTakeover.L44
