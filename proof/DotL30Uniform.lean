import DotL30Physical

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
open Unified.Laplace30 (SchemeTerminal ofFixed readLaw Passage22)
open Unified.Laplace30.Coarse (fullPrice windowPrice reader_lower reader_upper reader_short
  coarseRate coarseRate_pos LocalizedIto RawIto BridgeHalf raw_coarse_lower window_price_eq)
namespace Link30
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m}

open Unified.Laplace30 (Vanishing)

theorem as_white (D : ClockRoot.Driver Q G α) (e : α = 2) :
    ∃ W : WhiteNoise Q G, HEq D (ClockRoot.Driver.white W) := by
  cases D with
  | white W => exact ⟨W, HEq.rfl⟩
  | @marked ι N => exact False.elim (ι.2.2.ne e)

theorem as_marked (D : ClockRoot.Driver Q G α) (ι : Stable.Index) (e : α = ι.val) :
    ∃ M : Stable.MarkedPRM ι Q G, HEq D (ClockRoot.Driver.marked M) := by
  cases D with
  | white W => exact False.elim (ι.2.2.ne e.symm)
  | @marked ι' M =>
    have hi : ι' = ι := Subtype.ext e
    subst ι'
    exact ⟨M,HEq.rfl⟩

def AllCorrelation (α γ : ℝ) : Prop :=
  ∀ {Ξ : Type u} [m' : MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {L : Filtration ℝ≥0 m'} [L.IsComplete P] [L.IsRightContinuous]
    (D : ClockRoot.Driver P L α), Correlation D γ

def PriceBound (γ H C₀ R : ℝ) (ε : ℝ≥0) (c : ℝ) (S : Set Query) (δ : ℝ)
    (b : Fixed α) : Prop :=
  ∀ t ∈ S, ∀ μ ν : State, avg H μ ≤ C₀ →
    ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
    ∀ {Ξ : Type u} [m' : MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
      {L : Filtration ℝ≥0 m'} [L.IsComplete P] [L.IsRightContinuous]
      (D : ClockRoot.Driver P L α) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
      SchemePath D b.scheme γ μ Y y → SchemePath D b.scheme γ (μ+ν) X x →
      c * (ν.mass:ℝ) - δ ≤ ∫ ω, payoff t R ε (Y t.v ω,X t.v ω) ∂P

theorem eventually_small {r : ℕ → Fixed α} (hr : Vanishing (fun i => ofFixed (r i)))
    (n : ℕ) : ∀ᶠ i in atTop, smallAt n (r i) := by
  have small := hr.1.eventually (gt_mem_nhds (show (0:ℝ) < 1/((n:ℝ)+1) by positivity))
  filter_upwards [small,hr.2 (Icc (-(n:ℝ)) (n:ℝ)) isCompact_Icc.isBounded] with i hi hi'
  exact ⟨le_of_lt hi, hi'⟩

/-- The constants and the exhaustion threshold precede every choice of
actual noise, filtration, starting pair and physical realization. -/
theorem uniform (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H) (hC : 0 ≤ C₀)
    (br : ∃ c C, 0 < c ∧ 0 < C ∧ Half.{u} α γ c C)
    (ito : LowerRoute.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : AllCorrelation.{u} α γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ), 8 ≤ R ∧ 0 < ε ∧ 0 < c ∧
      ∀ S : Set Query, S.Finite → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      ∀ b : Fixed α, smallAt n b → PriceBound.{u} γ H C₀ R ε c S δ b := by
  obtain ⟨a,A,ha,hA,bridge⟩ := br
  by_cases ex : ∃ (Ξ : Type u) (m' : MeasurableSpace Ξ) (P : Measure Ξ)
      (_ : IsProbabilityMeasure P) (L : Filtration ℝ≥0 m') (_ : L.IsComplete P)
      (_ : L.IsRightContinuous), Nonempty (ClockRoot.Driver P L α)
  · obtain ⟨Ξ,m',P,hp,L,hL,hL',D⟩ := ex
    obtain ⟨D⟩ := D
    cases D with
    | white N =>
      obtain ⟨R,ε,c,hR,he,hc,h⟩ :=
        white_result N ok hH hC ha hA bridge ito pass (cor (.white N))
      refine ⟨R,ε,c,hR,he,hc,?_⟩
      intro S hs δ hd
      obtain ⟨n,hn⟩ := h S hs δ hd
      refine ⟨n,?_⟩
      intro b hb t ht μ ν hu hν hz hz' Ω m Q ip G iG jG M
      obtain ⟨W,e⟩ := as_white M rfl
      rw [eq_of_heq e]
      exact hn b hb t ht μ ν hu hν hz hz' W
    | @marked ι N =>
      obtain ⟨R,ε,c,hR,he,hc,h⟩ :=
        marked_result N ok hH hC ha hA bridge ito pass (cor (.marked N))
      refine ⟨R,ε,c,hR,he,hc,?_⟩
      intro S hs δ hd
      obtain ⟨n,hn⟩ := h S hs δ hd
      refine ⟨n,?_⟩
      intro b hb t ht μ ν hu hν hz hz' Ω m Q ip G iG jG M
      obtain ⟨W,e⟩ := as_marked M ι rfl
      rw [eq_of_heq e]
      exact hn b hb t ht μ ν hu hν hz hz' W
  · refine ⟨8,1,1,le_rfl,zero_lt_one,zero_lt_one,?_⟩
    intro S _ δ _
    refine ⟨0,?_⟩
    intro b _ t _ μ ν _ _ _ _ Ξ m' P hp L hL hL' D
    exact False.elim (ex ⟨Ξ,m',P,hp,L,hL,hL',⟨D⟩⟩)

end Link30
end DotIntegrals.Localized
end
