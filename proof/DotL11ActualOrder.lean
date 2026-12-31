import DotL11ActualGrid
import Unified.Laplace30.ActualConvex
import Unified.Laplace30.OrderMarkedTasks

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
variable {α γ H C₀ : ℝ}

open Unified.Laplace30 (value StartConvex)
open Unified.Laplace30.Coarse (perturbed perturbed_test full_price_eq)
open Unified.Laplace30.ShortTransfer (small_product_actual physical_marked_rows)

/-- All finite starts, with the terminal law of the given regularization. -/
theorem actual_product (ok : RootAux.Admissible α γ) : Product.{u} α γ :=
  fun b _ hs _ law L => small_product_actual ok (ofFixed b) hs law L _

theorem actual_convex_prices (ok : RootAux.Admissible α γ) : ConvexPrices.{u} α γ := by
  intro E m P F hr b t R ε hR _he
  have ht := zero_lt_one.trans_le t.hv
  have hs := hr.2 b t.v
  have h2 : (0:ℝ) < 2 := by norm_num
  have h := Unified.Laplace30.Coarse.convex_actual ok (ofFixed b) ht hs
    (perturbed_test t.pos h2 (show 0 ≤ (ε:ℝ) from ε.2) R)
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

theorem actual_comparison (ok : RootAux.Admissible α γ) :
    Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ :=
  Or.inr ⟨actual_product ok,actual_convex_prices ok⟩

open Unified.Local18 Unified.Local18.Focus
open scoped BoundedContinuousFunction
local instance : BorelSpace State := Unified.Theory15.stateBorel

/-- The same marked noise is used to read both the line and the mesh.
The correlation is for the actual joint pair on this driver. -/
theorem actual_continuous_pairs (ok : RootAux.Admissible α γ) :
    Unified.Laplace30.DualOrder.ContinuousPairs.{u} α γ := by
  apply Unified.Laplace30.DualOrder.source_pairs ok
  intro Ω m P ip F iF jF d b U p T ht
  cases d with
  | white W => trivial
  | marked N => exact ⟨physical_marked_rows p ok ht,
      Unified.Laplace30.DualOrder.marked_sign N b ok T⟩

theorem actual_all_correlation (ok : RootAux.Admissible α γ) :
    AllCorrelation.{u} α γ := by
  intro Ω m P ip F iF jF D b μ ν X Y x y hx hy ord T ht g ng ψ cψ nψ bψ dψ
  have bg : ∀ z, g z ≤ ‖g‖ := fun z =>
    (Real.norm_of_nonneg (ng z)).symm.le.trans (g.norm_coe_le_norm z)
  have h := (Unified.Laplace30.DualOrder.ordinary_order ok
    (b:=b) (d:=D) hx hy ht (actual_continuous_pairs ok (b:=b) (d:=D) hx hy T ht)
    g g.continuous.measurable ng ⟨_,bg⟩ ψ cψ.measurable nψ bψ dψ).2
  have eg : ∀ᵐ ω ∂P, Unified.Laplace30.gapAt X Y T ω = Local16.gapState X Y T ω := by
    filter_upwards [ord] with ω ho
    exact variation_of_sum (Measure.sub_add_cancel_of_le (ho T)).symm
  simp_rw [Unified.Laplace30.smooth_original]
  refine le_of_eq_of_le (integral_congr_ae ?_) h
  filter_upwards [eg] with ω ew
  simp only [ew, Unified.Laplace30.obs, Unified.Laplace30.DualOrder.obs]

theorem actual_pair_input (ok : RootAux.Admissible α γ) :
    FixedGrid.PairInput.{u} α γ :=
  Or.inl (actual_all_correlation ok)

end Link30
end DotIntegrals.Localized
end
