import KilledFromOne45
import L43.WhiteAll

/-! Construction from the two initial measures. The fixed-domain
comparison for the original projected noise is an explicit dependency.
The construction reuses L43 for the unrestricted state. -/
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


theorem white_from_initial45 (W : WhiteNoise P F) (hp : Plan G r T)
    (hx : Measurable[F 0] ξ) (hν : Measurable[F 0] ν) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (base : ∀ k, DensityComparison (SpatialInput.sequence W T k)
      full_line full_line (onD (spatialDomain none) c) (onD (spatialDomain none) c))
    (cmp : ∀ z ∈ r, Comparisons45 W T z c) :
    ∃ u v X Y, equation W T full_line ν (noneInserted F) c v ∧
      states W T full_line ν (noneInserted F) c v Y ∧
      WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        ∃ A J, Checked45 P F (WhiteRead45 W) G r T c u ξ X A ∧
          Domination45 P F (WhiteRead45 W) T c v ν X Y J) := by
  have hx' : ∀ᵐ ω ∂P, ∀ᵐ y ∂(ν ω).toMeasure, y ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => trivial
  have hs' (t) : SupportedAt P none (noneInserted F) t :=
    ae_of_all _ fun _ i => Fin.elim0 i
  obtain ⟨_,v,_,Y,_,hv,_,hy,_⟩ := white_pair W full_line full_line (Subset.refl _)
    pc hL hc base hν hν hx' hx' (ae_of_all _ fun _ => le_rfl)
    (fun t _ => hs' t) (fun t _ => hs' t) (ae_of_all _ fun _ _ _ _ => le_rfl)
  obtain ⟨u,X,g⟩ := white_from_one45 hp hx h0 hs pc hL hc hy hv cmp
  exact ⟨u,v,X,Y,hv,hy,g⟩

end Unified.DotTakeover.L44
