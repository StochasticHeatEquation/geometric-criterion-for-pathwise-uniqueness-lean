import DotL30Limit

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Unified.Local17.Physical (powerIndex)
open Unified.Laplace30 (scheme_data SchemeTerminal ofFixed readLaw Passage22)
open Unified.Laplace30.Coarse (fullPrice windowPrice reader_lower reader_upper reader_short
  coarseRate coarseRate_pos LocalizedIto RawIto BridgeHalf raw_coarse_lower window_price_eq)
namespace Link30
namespace FixedGrid
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]
variable {Ξ : Type u} [m' : MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {L : Filtration ℝ≥0 m'} [L.IsComplete P] [L.IsRightContinuous]

/-- B106 identifies the ordered tuple, including its dependence.
The first coordinate is the lower initial state. -/
theorem pair_law (ok : RootAux.Admissible α γ) (b : Fixed α)
    {D : ClockRoot.Driver Q G α} {D' : ClockRoot.Driver P L α}
    {μ κ : State} {X Y : Paths.Process Ω} {x y : Paths.Field Ω}
    {X' Y' : Paths.Process Ξ} {x' y' : Paths.Field Ξ}
    (hy : SchemePath D b.scheme γ μ Y y) (hx : SchemePath D b.scheme γ κ X x)
    (hy' : SchemePath D' b.scheme γ μ Y' y') (hx' : SchemePath D' b.scheme γ κ X' x')
    (s : ℝ≥0) :
    Q.map (fun ω => (Y s ω,X s ω)) = P.map (fun ω => (Y' s ω,X' s ω)) := by
  cases D with
  | white N =>
    obtain ⟨W,e⟩ := as_white D' rfl
    have hw := eq_of_heq e
    subst D'
    obtain ⟨ρ,hρ,K,hK,f,hf⟩ := white_flow N b.regular ok
    have h := hf.2.2.2.2 N (μ,κ) hy hx s
    exact h.trans (hf.2.2.2.2 W (μ,κ) hy' hx' s).symm
  | @marked ι N =>
    obtain ⟨W,e⟩ := as_marked D' ι rfl
    have hw := eq_of_heq e
    subst D'
    obtain ⟨ρ,hρ,K,hK,f,hf⟩ := marked_flow N b.regular ok
    have h := hf.2.2.2.2 N (μ,κ) hy hx s
    exact h.trans (hf.2.2.2.2 W (μ,κ) hy' hx' s).symm

theorem one_law (ok : RootAux.Admissible α γ) (b : Fixed α)
    {D : ClockRoot.Driver Q G α} {D' : ClockRoot.Driver P L α}
    {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω}
    {X' : Paths.Process Ξ} {x' : Paths.Field Ξ}
    (hx : SchemePath D b.scheme γ μ X x)
    (hx' : SchemePath D' b.scheme γ μ X' x') (s : ℝ≥0) :
    Q.map (X s) = P.map (X' s) := by
  have hm : Measurable (X s) := ((scheme_data hx).adapted s).mono (G.le s) le_rfl
  have hn : Measurable (X' s) := ((scheme_data hx').adapted s).mono (L.le s) le_rfl
  have h := congrArg (fun J : Measure States => J.map Prod.fst)
    (pair_law ok b hx hx hx' hx' s)
  change (Q.map (fun ω => (X s ω,X s ω))).map Prod.fst =
    (P.map (fun ω => (X' s ω,X' s ω))).map Prod.fst at h
  rw [Measure.map_map measurable_fst (hm.prodMk hm),
    Measure.map_map measurable_fst (hn.prodMk hn)] at h
  exact h

end FixedGrid

end Link30
end DotIntegrals.Localized
end
