import DotLocalizedPhysical
import Unified.Laplace30.ReaderCoarse
import CheckRawRoute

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

theorem price_full (ρ : Measure E) (f : Reader E) (s : ℝ≥0)
    (t : Query) {R : ℝ} (hr : 8 ≤ R) (ε : ℝ≥0) :
    lap ρ f s (t.full R ε) = fullPrice ρ f s R t.η 2 ε := by
  funext x
  apply integral_congr_ae
  filter_upwards with w
  change Real.exp (-(t.full R ε).fn ((f (x,w)).val s)) = _
  rw [t.full_eq hr]
  rfl

def Readable (γ : ℝ) (P : Fixed α → Measure E) (F : Fixed α → Reader E) : Prop :=
  (∀ b, Measurable (F b)) ∧
    ∀ b s, SchemeTerminal.{u} (ofFixed b) γ s (readLaw (P b) (F b) s)

def ShortPrices (α γ K : ℝ) : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (P : Fixed α → Measure E) (F : Fixed α → Reader E),
    Readable.{u} γ P F →
    LocalShort (regularLimit α) P F K (powerIndex α γ + 1/2)

theorem short (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (mesh : Passage22.{u} ha hg) :
    ∃ K, 1 ≤ K ∧ ShortPrices.{u} α γ K := by
  obtain ⟨K,hK,h⟩ := reader_short ha hg mesh
  refine ⟨K,hK,?_⟩
  intro E m P F hr t R ε hR _ s hs δ hd
  have ev := h E (regularLimit _) P F (fun _ he M => regular_small he M)
    hr.1 hr.2 R t.η 2 ε t.pos (by norm_num) ε.2 s hs δ hd
  filter_upwards [ev] with b hb
  intro x y ord
  rw [price_full _ _ _ t hR ε]
  exact hb x y ord

def LowPrices (α γ H C₀ U : ℝ) : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (P : Fixed α → Measure E) (F : Fixed α → Reader E),
    Readable.{u} γ P F → ∀ (t : Query) (R : ℝ), 8 ≤ R → ∀ᶠ b in regularLimit α,
    ∀ μ, avg H μ ≤ C₀ →
      Real.exp (-budget U 1 H R) ≤ lap (P b) (F b) t.v (t.big R) μ

def LowerRoute (α γ : ℝ) : Prop :=
  (∀ b : Fixed α, ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → LocalizedIto.{u} (ofFixed b) γ t) ∨
  (∀ b : Fixed α, ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → RawIto.{u} (ofFixed b) γ t)

theorem lower (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) (hito : LowerRoute.{u} α γ) :
    ∃ U, 0 < U ∧ LowPrices.{u} α γ H C₀ U := by
  let L := Real.sqrt (24*(2/(α-α*γ)))
  rcases hito with hw | hu
  · obtain ⟨U,hU,h⟩ := reader_lower.{u} ha hg hH hC
    refine ⟨U,hU,?_⟩
    intro E m P F hr t R hR
    filter_upwards [regular_small t.pos (R+L)] with b hb
    intro μ hm
    unfold budget
    rw [one_mul]
    exact h b t.v t.hv t.hv' E (P b) (F b) (hr.1 b) (hr.2 b t.v)
      (hw b _ t.hv t.hv') R t.η (by linarith) t.pos t.le hb.1 hb.2 μ hm
  · obtain ⟨U,hU,h⟩ := raw_coarse_lower.{u} ha hg hH hC
    refine ⟨U,hU,?_⟩
    intro E m P F hr t R hR
    filter_upwards [regular_small t.pos (R+L)] with b hb
    intro μ hm
    unfold budget
    rw [one_mul]
    have h1 : 1 ≤ (t.v:ℝ) := by exact_mod_cast t.hv
    have h2 : (t.v:ℝ) ≤ 2 := by exact_mod_cast t.hv'
    have h' := h (ofFixed b) _ h1 h2 _ (hr.2 b t.v) (hu b _ t.hv t.hv') μ hm
      R t.η (by linarith) t.pos t.le hb.1 hb.2
    rw [window_price_eq (hr.1 b) t.v t.pos (show MeasurableSet (Metric.ball (0:ℝ) R) from ball_borel R)] at h'
    exact h'

def Half (α γ c C : ℝ) : Prop :=
  ∀ b : Fixed α, ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → BridgeHalf.{u} (ofFixed b) γ t c C

theorem upper (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (bridge : Half.{u} α γ c C)
    {P : Fixed α → Measure E} {F : Fixed α → Reader E} (hr : Readable.{u} γ P F)
    (b : Fixed α) (t : Query) (A : ℝ) (ha' : 1 ≤ A)
    (π : ProbabilityMeasure ℝ) (hi : Integrable (fun y : ℝ => y^2) (π : Measure ℝ))
    (hm : (∫ y, y^2 ∂(π : Measure ℝ)) ≤ 1) :
    let d := coarseRate 1 c (powerIndex α γ) γ
    lap (P b) (F b) t.v t.unit (A.toNNReal • π.toFiniteMeasure) ≤
      (2*C)*Real.exp (-(d*A^(1-γ))) + Real.exp (-(2*d*A/t.η)) :=
  reader_upper ha hg hc hC b t.v t.hv t.hv' (hr.1 b) (hr.2 b _)
    (bridge b _ t.hv t.hv') π hi hm ha' t.pos

end Link30
end DotIntegrals.Localized
end
