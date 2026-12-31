import DotL30Convex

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


open Unified.Local18 Unified.Local18.Focus
open Unified.Laplace30 (value mass value_nn delta short_laplace_reduced)
open Unified.Laplace30.Coarse (cap perturbed perturbed_test perturbed_decay full_price_eq)

theorem product_short (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (product : Product.{u} α γ) : ∃ K, 1 ≤ K ∧ ShortPrices.{u} α γ K := by
  obtain ⟨K,hK,Hs⟩ := short_laplace_reduced.{u} ha hg
  refine ⟨K,hK,?_⟩
  intro E m P F hr t R ε hR _ s hs δ hd
  let g := perturbed R t.η 2 ε
  have h2 : (0:ℝ) < 2 := by norm_num
  have htest : ∀ h ∈ ({g} : Set (ℝ → ℝ)), Unified.Laplace30.Test h (cap t.η 2 ε) := by
    intro h hh
    rw [show h = g from hh]
    exact perturbed_test t.pos h2 ε.2 R
  obtain ⟨ξ,M,hξ,_,h⟩ := Hs s hs {g} _ htest (perturbed_decay h2 ε.2 R t.η) δ hd
  filter_upwards [regular_small hξ M] with b hb
  intro x y hxy
  let ν := variationState y x
  have eq : x + ν = y := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add,add_comm]
    exact (ordered_sum hxy).symm
  have h₂ := (h (ofFixed b) hb.1 hb.2 _ (hr.2 b s) g (mem_singleton _) x ν).2
  let a := powerIndex α γ + 1/2
  let Q := readLaw (P b) (F b) s
  have cost : delta Q g x ν ≤ value Q g x * (K * (s:ℝ)^(-a) * mass ν + δ) := by
    by_cases hn : mass ν < (s:ℝ)^a
    · have hp := product b s hs _ (hr.2 b s) (cap t.η 2 ε)
      exact h₂ (hp.extend_test (hr.2 b s) ⟨ha.1,ha.2,hg.1,hg.2⟩ hs
        (htest _ (mem_singleton _)) x ν hn)
    · have hv := NNReal.coe_pos.mpr hs
      have hh : 1 ≤ (s:ℝ)^(-a) * mass ν := by
        rw [Real.rpow_neg hv.le,inv_mul_eq_div]
        exact (one_le_div (by positivity)).mpr (le_of_not_gt hn)
      have h' : 1 ≤ K * (s:ℝ)^(-a) * mass ν + δ := by
        rw [mul_assoc]
        exact (one_le_mul_of_one_le_of_one_le hK hh).trans (le_add_of_nonneg_right hd.le)
      exact (sub_le_self _ (value_nn _ _ _)).trans
        (le_mul_of_one_le_right (value_nn _ _ _) h')
  unfold delta g Q ν at cost
  unfold ν at eq
  rw [eq,←Unified.Laplace30.mass_gap hxy,full_price_eq (ρ:=P b) (hr.1 b) s t.pos h2 (show 0 ≤ (ε:ℝ) from ε.2) R,
    full_price_eq (ρ:=P b) (hr.1 b) s t.pos h2 (show 0 ≤ (ε:ℝ) from ε.2) R] at cost
  rw [price_full _ _ _ t hR ε]
  exact cost

def Comparison (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : Prop :=
  Passage22.{u} ha hg ∨ (Product.{u} α γ ∧ ConvexPrices.{u} α γ)

theorem comparisons (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (pass : Comparison.{u} ha hg) :
    ∃ K, 1 ≤ K ∧ ShortPrices.{u} α γ K ∧ ConvexPrices.{u} α γ := by
  rcases pass with mesh | ⟨hp,hc⟩
  · obtain ⟨K,hK,hs⟩ := short ha hg mesh
    exact ⟨K,hK,hs,fun _ _ _ _ hr => convex ha hg mesh hr⟩
  · obtain ⟨K,hK,hs⟩ := product_short ha hg hp
    exact ⟨K,hK,hs,hc⟩

end Link30
end DotIntegrals.Localized
end
