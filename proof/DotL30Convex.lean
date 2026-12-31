import DotL30Estimates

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

open Unified.Laplace30 (value StartConvex)
open Unified.Laplace30.Coarse (perturbed perturbed_test full_price_eq)

/-- Convexity along ordered chords follows from the actual finite mesh
duality and the convergence witnesses, with the same kernel as the price. -/
theorem convex (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (mesh : Passage22.{u} ha hg) {P : Fixed α → Measure E} {F : Fixed α → Reader E}
    (hr : Readable.{u} γ P F) (b : Fixed α) (t : Query) (R : ℝ) (ε : ℝ≥0)
    (hR : 8 ≤ R) (_he : 0 < ε) :
    ConvexTest (P b) (F b) t R ε := by
  have ht := zero_lt_one.trans_le t.hv
  have hs := hr.2 b t.v
  obtain ⟨family,hw,hc⟩ := mesh t.v ht _ _ hs
  have h2 : (0:ℝ) < 2 := by norm_num
  have h := (Unified.Laplace30.Mesh.actual_order ht hs.prob (hs.mean ht) hw hc
    (perturbed_test t.pos h2 (show 0 ≤ (ε:ℝ) from ε.2) R)).1
  have eq : value (readLaw (P b) (F b) t.v) (perturbed R t.η 2 ε) =
      lap (P b) (F b) t.v (t.full R ε) := by
    rw [price_full _ _ _ t hR ε]
    exact funext (full_price_eq (hr.1 b) _ t.pos h2 ε.2 R)
  rw [eq] at h
  intro μ ν z hz
  have hsum : (1-z)+z=1 := tsub_add_cancel_of_le hz
  have heq : (1-z) • μ + z • (μ+ν) = μ+z • ν := by
    rw [smul_add,← add_assoc,← add_smul,hsum,one_smul]
  have H := h μ (μ+ν) _ _ hsum
  rw [heq,NNReal.coe_sub hz,NNReal.coe_one] at H
  exact H

def ConvexPrices (α γ : ℝ) : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (P : Fixed α → Measure E) (F : Fixed α → Reader E),
    Readable.{u} γ P F → ∀ b t R ε, 8 ≤ R → 0 < ε → ConvexTest (P b) (F b) t R ε

def Product (α γ : ℝ) : Prop :=
  ∀ (b : Fixed α) (s : ℝ≥0), 0 < s → ∀ P, SchemeTerminal.{u} (ofFixed b) γ s P →
    ∀ L : ℝ, Unified.Laplace30.SmallProduct P L ((s:ℝ)^(powerIndex α γ + 1/2))

end Link30
end DotIntegrals.Localized
end
