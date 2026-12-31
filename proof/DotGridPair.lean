import DotGridLaw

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


open Unified.Local18 Unified.Local18.Focus
open Unified.Laplace30 (HeatCorrelation ContinuousCorrelation gapAt gap_law obs)
open scoped BoundedContinuousFunction
local instance : BorelSpace State := Unified.Theory15.stateBorel

/-- The upstream statement for a single actual same-driver pair.
No marginal product law is substituted for the law of the pair. -/
def SinglePair (α γ : ℝ) : Prop :=
  ∀ (b : Fixed α) (μ ν : State) (s : ℝ≥0), 0 < s →
    ∃ (Ξ : Type u) (m' : MeasurableSpace Ξ) (P : Measure Ξ) (_ : IsProbabilityMeasure P)
      (L : Filtration ℝ≥0 m') (_ : L.IsComplete P) (_ : L.IsRightContinuous)
      (D : ClockRoot.Driver P L α) (X Y : Paths.Process Ξ) (x y : Paths.Field Ξ),
      SchemePath D b.scheme γ (μ+ν) X x ∧ SchemePath D b.scheme γ μ Y y ∧
      ContinuousCorrelation P (gapAt X Y s) (Y s)

theorem actual_heat (ok : RootAux.Admissible α γ) (one : SinglePair.{u} α γ) :
    AllCorrelation.{u} α γ := by
  intro Ω m Q ip G iG jG D b μ ν X Y x y hx hy ord s hs
  obtain ⟨Ξ,m',P,hp,L,iL,jL,D',X',Y',x',y',hx',hy',hcov⟩ := one b μ ν s hs
  letI := m'
  letI := hp
  letI := iL
  letI := jL
  have law := pair_law ok b hy hx hy' hx' s
  have mxy : Measurable (fun ω => (Y s ω,X s ω)) :=
    (((scheme_data hy).adapted s).mono (G.le s) le_rfl).prodMk
      (((scheme_data hx).adapted s).mono (G.le s) le_rfl)
  have mxy' : Measurable (fun ω => (Y' s ω,X' s ω)) :=
    (((scheme_data hy').adapted s).mono (L.le s) le_rfl).prodMk
      (((scheme_data hx').adapted s).mono (L.le s) le_rfl)
  have tr (f : States → ℝ) (mf : Measurable f) :
      (∫ ω, f (Y s ω,X s ω) ∂Q) = ∫ ω, f (Y' s ω,X' s ω) ∂P := by
    have h := congrArg (fun M : Measure States => ∫ z, f z ∂M) law
    change (∫ z, f z ∂Q.map (fun ω => (Y s ω,X s ω))) =
      ∫ z, f z ∂P.map (fun ω => (Y' s ω,X' s ω)) at h
    rw [integral_map mxy.aemeasurable mf.aestronglyMeasurable,
      integral_map mxy'.aemeasurable mf.aestronglyMeasurable] at h
    exact h
  intro g ng ψ cψ nψ bψ dψ
  have bg : ∀ z, g z ≤ ‖g‖ := fun z =>
    (Real.norm_of_nonneg (ng z)).symm.le.trans (g.norm_coe_le_norm z)
  have tg : Unified.Laplace30.Test g ‖g‖ := ⟨g.continuous.measurable,ng,bg⟩
  let A := fun z : States => obs g (variationState z.2 z.1)
  let B := fun z : States => ψ z.1
  have ma : Measurable A := tg.obs_meas.comp (variationMeas measurable_snd measurable_fst)
  have mb : Measurable B := cψ.measurable.comp measurable_fst
  have cost : (∫ ω, A (Y s ω,X s ω) * B (Y s ω,X s ω) ∂Q) ≤
      (∫ ω, A (Y s ω,X s ω) ∂Q) * ∫ ω, B (Y s ω,X s ω) ∂Q := by
    rw [tr (fun z => A z * B z) (ma.mul mb),tr A ma,tr B mb]
    exact hcov g ng ψ cψ nψ bψ dψ
  have he := (borel_mean (gap_law (r:=ofFixed b) hx hy ord) hs
    g.continuous.measurable ng bg).2
  simp_rw [Unified.Laplace30.smooth_original]
  exact cost.trans_eq (congrArg (fun z => z * ∫ ω, ψ (Y s ω) ∂Q) he)

end FixedGrid

end Link30
end DotIntegrals.Localized
end
