import DotL30Uniform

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


/-- The sharp nonnegative error for each query family and regularization.
Only its tail is used. In particular, no regularization sequence is chosen. -/
def error (γ H C₀ R : ℝ) (ε : ℝ≥0) (c : ℝ) (S : Set Query) (b : Fixed α) :=
  sInf {δ : ℝ | 0 ≤ δ ∧ PriceBound.{u} γ H C₀ R ε c S δ b}

variable {R c : ℝ} {ε : ℝ≥0} {S : Set Query}

theorem error_nonneg (b : Fixed α) : 0 ≤ error.{u} γ H C₀ R ε c S b :=
  Real.sInf_nonneg fun _ h => h.1

theorem sharp_bound (b : Fixed α) {δ : ℝ} (hd : 0 ≤ δ)
    (h : PriceBound.{u} γ H C₀ R ε c S δ b) :
    PriceBound.{u} γ H C₀ R ε c S (error.{u} γ H C₀ R ε c S b) b := by
  intro t ht μ ν hu hν hz hz' Ω m Q ip G iG jG D Y X y x hy hx
  apply sub_le_comm.mp
  refine le_csInf (s:={d : ℝ | 0 ≤ d ∧ PriceBound.{u} γ H C₀ R ε c S d b})
    ⟨δ,hd,h⟩ ?_
  intro d h'
  exact sub_le_comm.mp (h'.2 t ht μ ν hu hν hz hz' D hy hx)

theorem uniform_error
    (h : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      ∀ b : Fixed α, smallAt n b → PriceBound.{u} γ H C₀ R ε c S δ b) :
    Tendsto (error.{u} γ H C₀ R ε c S) (regularLimit α) (𝓝 0) ∧
      ∀ᶠ b in regularLimit α,
        PriceBound.{u} γ H C₀ R ε c S (error.{u} γ H C₀ R ε c S b) b := by
  constructor
  · refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun b =>
      ha.trans_le (error_nonneg b),?_⟩
    intro a ha
    obtain ⟨n,hn⟩ := h (a/2) (half_pos ha)
    refine eventually_regular.mpr ⟨n,?_⟩
    intro b hb
    exact lt_of_le_of_lt
      (csInf_le (s:={d : ℝ | 0 ≤ d ∧ PriceBound.{u} γ H C₀ R ε c S d b})
        ⟨0,fun _ h' => h'.1⟩ (show a/2 ∈ _ from ⟨(half_pos ha).le,hn b hb⟩))
      (half_lt_self ha)
  · obtain ⟨n,hn⟩ := h 1 zero_lt_one
    exact eventually_regular.mpr ⟨n,fun b hb => sharp_bound b zero_le_one (hn b hb)⟩

open Unified.Laplace30 (Regularization Vanishing)

def fixed (r : Regularization α) : Fixed α :=
  ⟨r.ξ,r.positive,r.D,r.interval,r.bounded,r.full⟩

theorem vanishing_limit {r : ℕ → Regularization α} (hr : Vanishing r) :
    Tendsto (fun i => fixed (r i)) atTop (regularLimit α) := by
  refine tendsto_def.mpr ?_
  intro A h
  obtain ⟨n,hn⟩ := h
  filter_upwards [eventually_small (r:=fun i => fixed (r i)) hr n] with i hi
  exact hn _ hi

end Link30
end DotIntegrals.Localized
end
