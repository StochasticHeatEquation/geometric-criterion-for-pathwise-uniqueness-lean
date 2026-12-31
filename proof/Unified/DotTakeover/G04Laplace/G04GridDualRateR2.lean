import Unified.DotTakeover.G04Laplace.G04GridCellR4
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 800000
namespace G04.Dual.Grid
open Smooth Weights ArcTest

variable {E : Type} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {V : Paths.Process E} {v : Paths.Field E} {σ : E → WithTop ℝ≥0} {T s t : ℝ≥0}
    {A : Set E} {α ε : ℝ} {b : Branch}

/-- Exact physical dual symbol readout. The stopped occupation is the real
v^α ds dy clock, restricted to this physical cell, with the same original
left state, not an independent or resampled symbol. -/
def physicalDualPayment (b : Branch) (ε α : ℝ) (V : Paths.Process E) (v : Paths.Field E)
    (σ : E → WithTop ℝ≥0) (T s t : ℝ≥0) (A : Set E) (h : ℝ) (ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ in A, ∫⁻ p in slab s t,
    laplacePair (h+(t:ℝ)-p.1) (Function.leftLim (fun a => V a ζ) p.1.toNNReal) ν *
    ENNReal.ofReal (b.symbol ε (HeatStart.evolve ν (h+(t:ℝ)-p.1) p.2))
      ∂occ α v σ T ζ ∂Q

theorem dualPayment_physical (hc : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ))
    (hA : MeasurableSet A) (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    dualPayment (Q:=Q) b ε α V v σ T s t A h hh ν =
      physicalDualPayment (Q:=Q) b ε α V v σ T s t A h ν := by
  unfold dualPayment physicalDualPayment
  rw [← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hc] with ζ hcad
  let R := (t:ℝ)+h/2
  let f := test ν (h/2) (half_pos hh)
  let g (p : ℝ × ℝ) := laplacePair (h+(t:ℝ)-p.1)
    (Function.leftLim (fun a => V a ζ) p.1.toNNReal) ν *
    ENNReal.ofReal (b.symbol ε (HeatStart.evolve ν (h+(t:ℝ)-p.1) p.2))
  change occCell α v σ T (cellSymbol b ε V s t A R f) ζ =
    A.indicator (fun ζ => ∫⁻ p in slab s t, laplacePair (h+(t:ℝ)-p.1)
      (Function.leftLim (fun a => V a ζ) p.1.toNNReal) ν *
      ENNReal.ofReal (b.symbol ε (HeatStart.evolve ν (h+(t:ℝ)-p.1) p.2))
        ∂occ α v σ T ζ) ζ
  by_cases hζ : ζ ∈ A
  · rw [indicator_of_mem hζ]
    change (∫⁻ p, cellSymbol b ε V s t A R f (ζ,p) ∂occ α v σ T ζ) =
      ∫⁻ p in slab s t, g p ∂occ α v σ T ζ
    rw [← lintegral_indicator (slab_meas s t)]
    apply lintegral_congr_ae
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ] with p hp
    have hp0 : 0 ≤ p.1 := hp.1.le
    have hpcoe := Real.coe_toNNReal _ hp0
    have eq : p.1.toNNReal ∈ Ioc s t ↔ p ∈ slab s t := by
      simp only [slab,mem_prod,mem_Ioc,mem_univ,and_true]
      rw [← NNReal.coe_lt_coe,← NNReal.coe_le_coe,hpcoe]
    by_cases hcell : p ∈ slab s t
    · have hmem : (p.1.toNNReal,ζ) ∈ cellSet s t A := ⟨eq.mpr hcell,hζ⟩
      have hpre : 0 ≤ weightedPre (fun a => V a ζ) R f p.1 :=
        weightedPair_nonneg R f (test_nonneg ν (half_pos hh)) _ _
      have hlag : (p.1.toNNReal:ℝ) < R := by
        rw [hpcoe]
        have hp1 : p.1 ≤ (t:ℝ) := hcell.1.2
        unfold R
        linarith
      have hPair : weightedPre (fun a => V a ζ) R f p.1 =
          pair (h+(t:ℝ)-p.1) (Function.leftLim (fun a => V a ζ) p.1.toNNReal) ν := by
        unfold weightedPre f
        rw [weightedPair_test _ _ (half_pos hh) R p.1.toNNReal hlag,hpcoe,
          show R-p.1+h/2 = h+(t:ℝ)-p.1 by unfold R; ring]
      have hheat : cellHeat R f p = HeatStart.evolve ν (h+(t:ℝ)-p.1) p.2 := by
        unfold cellHeat f
        rw [heat_test ν (half_pos hh) (sub_pos.mpr hlag),hpcoe,
          show R-p.1+h/2 = h+(t:ℝ)-p.1 by unfold R; ring]
      simp only [cellSymbol,cellWeight,indicator_of_mem hmem,indicator_of_mem hcell,
        weightedLeft_eq hcad R f p.1,hPair,hheat,g,laplacePair]
      rw [max_eq_left (pair_nonneg _ _ _)]
    · have hmem : (p.1.toNNReal,ζ) ∉ cellSet s t A := fun he => hcell (eq.mp he.1)
      simp only [cellSymbol,cellWeight,indicator_of_notMem hmem,indicator_of_notMem hcell,zero_mul]
  · rw [indicator_of_notMem hζ]
    unfold occCell
    have he : (fun p => cellSymbol b ε V s t A R f (ζ,p)) = fun _ => 0 := by
      funext p
      have hn : (p.1.toNNReal,ζ) ∉ cellSet s t A := fun he => hζ he.2
      simp [cellSymbol,cellWeight,indicator_of_notMem hn]
    rw [he,lintegral_zero]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.dualPayment_physical
