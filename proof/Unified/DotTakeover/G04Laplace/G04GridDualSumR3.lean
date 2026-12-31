import Unified.DotTakeover.G04Laplace.G04GridDualReadR3
import Unified.DotTakeover.G04Laplace.G04GridForwardSumR1
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open ArcTest

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω}
    {V : Paths.Process E} {v : Paths.Field E} {σ : E → WithTop ℝ≥0} {R T : ℝ≥0}
    {B : Set Ω} {α ε h : ℝ} {b : Branch} [G.IsRightContinuous]

theorem endTime_le_stop (ζ : E) : (endTime T σ ζ : WithTop ℝ≥0) ≤ σ ζ := by
  cases he : σ ζ with
  | top => exact le_top
  | coe q =>
    exact WithTop.coe_le_coe.mpr (by simp only [endTime,he,WithTop.untopD_coe]; exact min_le_right _ _)

theorem occ_cell_alive (ζ : E) (s t : ℝ≥0) :
    ∀ᵐ p ∂(occ α v σ T ζ).restrict (slab s t), ζ ∈ aliveEvent σ s := by
  filter_upwards [ae_restrict_of_ae (occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ),
    ae_restrict_mem (slab_meas s t)] with p hp hcell
  have hlt : s < endTime T σ ζ := NNReal.coe_lt_coe.mp (hcell.1.1.trans_le hp.2)
  exact (WithTop.coe_lt_coe.mpr hlt).trans_le (endTime_le_stop ζ)

def gridDualRead (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω)
    (V : Paths.Process E) (R T : ℝ≥0) (b : Branch) (ε h : ℝ) (n : ℕ)
    (ζ : E) (p : ℝ × ℝ) : ℝ≥0∞ :=
  let k := meshIndex T n p.1.toNNReal
  ∫⁻ ω in B, dualRead V (X (R-mesh T n (k+1))) b ε h (mesh T n (k+1)) ((ω,ζ),p) ∂P

theorem dual_integral_kernel_meas (hX : Adapted F X) (hV : Adapted G V)
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ)) (he : 0 < ε) (s t : ℝ≥0) :
    Measurable (fun ζ => ∫⁻ p in slab s t, ∫⁻ ω in B,
      dualRead V (X (R-t)) b ε h t ((ω,ζ),p) ∂P ∂occ α v σ T ζ) := by
  let g (z : E × (ℝ × ℝ)) := ∫⁻ ω in B, dualRead V (X (R-t)) b ε h t ((ω,z.1),z.2) ∂P
  have hg0 := dualRead_meas hV (X (R-t)) ((hX _).mono (F.le _) le_rfl) b he h t
  have hg1 : Measurable (fun z : (E × (ℝ × ℝ)) × Ω =>
      dualRead V (X (R-t)) b ε h t ((z.2,z.1.1),z.1.2)) :=
    hg0.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
  have hg : Measurable g := hg1.lintegral_prod_right' (ν:=P.restrict B)
  let U : Set (E × (ℝ × ℝ)) := Prod.snd ⁻¹' slab s t
  have hU : MeasurableSet U := measurable_snd (slab_meas s t)
  have hm := finiteKernel_lintegral_meas_general (occFinite α v σ T hf)
    (occFinite_meas hv hs hf) (U.indicator g) (hg.indicator hU)
  convert hm using 1
  funext ζ
  change (∫⁻ p in slab s t, g (ζ,p) ∂occ α v σ T ζ) = ∫⁻ p, U.indicator g (ζ,p) ∂occ α v σ T ζ
  rw [← lintegral_indicator (slab_meas s t)]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ slab s t
  · have hp' : (ζ,p) ∈ U := hp
    rw [indicator_of_mem hp,indicator_of_mem hp']
  · have hp' : (ζ,p) ∉ U := hp
    rw [indicator_of_notMem hp,indicator_of_notMem hp']

theorem dual_cell_no_dead_occupation (hX : Adapted F X) (hV : Adapted G V)
    (hc : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ))
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ)) (he : 0 < ε) (hh : 0 < h) (s t : ℝ≥0) :
    (∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε α V v σ T s t (aliveEvent σ s) h
          (X (R-t) ω) ∂P) =
      ∫⁻ ζ, ∫⁻ p in slab s t, ∫⁻ ω in B, dualRead V (X (R-t)) b ε h t ((ω,ζ),p) ∂P
        ∂occ α v σ T ζ ∂Q := by
  have hA := G.le s _ (aliveEvent_meas hs s)
  rw [dual_cell_fubini hV hc hv hs hf (X (R-t)) ((hX _).mono (F.le _) le_rfl) hA b he h hh s t,
    ← lintegral_indicator hA]
  apply lintegral_congr
  intro ζ
  by_cases hζ : ζ ∈ aliveEvent σ s
  · rw [indicator_of_mem hζ]
  · rw [indicator_of_notMem hζ]
    symm
    calc
      _ = ∫⁻ p in slab s t, (0:ℝ≥0∞) ∂occ α v σ T ζ := by
        apply lintegral_congr_ae
        filter_upwards [occ_cell_alive (α:=α) (v:=v) (T:=T) (σ:=σ) ζ s t] with p hp
        exact (hζ hp).elim
      _ = _ := lintegral_zero


theorem gridDual_sum_read (hX : Adapted F X) (hV : Adapted G V)
    (hc : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ))
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ)) (he : 0 < ε) (hh : 0 < h)
    (hT : 0 < T) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), gridDual P Q B X V v σ T R (mesh T n) b α ε h i) =
      ∫⁻ ζ, ∫⁻ p, gridDualRead P B X V R T b ε h n ζ p ∂occ α v σ T ζ ∂Q := by
  let g (i : ℕ) (ζ : E) (p : ℝ × ℝ) := ∫⁻ ω in B,
    dualRead V (X (R-mesh T n (i+1))) b ε h (mesh T n (i+1)) ((ω,ζ),p) ∂P
  let a (i : ℕ) (ζ : E) := ∫⁻ p in slab (mesh T n i) (mesh T n (i+1)), g i ζ p ∂occ α v σ T ζ
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∫⁻ ζ, a i ζ ∂Q := by
      apply Finset.sum_congr rfl
      intro i hi
      exact dual_cell_no_dead_occupation hX hV hc hv hs hf he hh _ _
    _ = ∫⁻ ζ, ∑ i ∈ Finset.range (n+1), a i ζ ∂Q := by
      symm
      apply lintegral_finsetSum
      intro i hi
      exact dual_integral_kernel_meas hX hV hv hs hf he _ _
    _ = _ := by
      apply lintegral_congr
      intro ζ
      have hp := mesh_partition_lintegral (occ α v σ T ζ) Prod.fst measurable_fst hT n (fun i => g i ζ)
      rw [show (∑ i ∈ Finset.range (n+1), a i ζ) = (∑ i ∈ Finset.range (n+1),
        ∫⁻ z in Prod.fst ⁻¹' Ioc (mesh T n i:ℝ) (mesh T n (i+1):ℝ), g i ζ z ∂occ α v σ T ζ) by
          apply Finset.sum_congr rfl
          intro i hi
          have heq : slab (mesh T n i) (mesh T n (i+1)) = Prod.fst ⁻¹' Ioc (mesh T n i:ℝ) (mesh T n (i+1):ℝ) := by
            ext z
            simp [slab]
          unfold a
          rw [heq], hp]
      have hrest : (occ α v σ T ζ).restrict (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)) = occ α v σ T ζ := by
        apply Measure.restrict_eq_self_of_ae_mem
        filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ] with p hp
        exact ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
      rw [hrest]
      rfl

end G04.Dual.Grid
#print axioms G04.Dual.Grid.endTime_le_stop
#print axioms G04.Dual.Grid.occ_cell_alive
#print axioms G04.Dual.Grid.dual_integral_kernel_meas
#print axioms G04.Dual.Grid.dual_cell_no_dead_occupation
#print axioms G04.Dual.Grid.gridDual_sum_read
