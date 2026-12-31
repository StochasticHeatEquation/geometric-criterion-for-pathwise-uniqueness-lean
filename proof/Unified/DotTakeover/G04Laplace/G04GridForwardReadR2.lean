import Unified.DotTakeover.G04Laplace.G04GridMeasR4
import Unified.DotTakeover.G04Laplace.G04GridPartitionR2
import Unified.DotTakeover.G04Laplace.G04GridRateR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth Unified.Local16

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {B : Set Ω} {A : Set E}

/-- Nonnegative jointly measurable scalar version of the actual forward
generator. Exceptional non-cadlag paths do not enlarge the filtration. -/
def forwardRead (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (ν : E → FiniteMeasure ℝ) (R q : ℝ≥0) (α j h : ℝ) (z : ℝ≥0 × E) : ℝ≥0∞ :=
  ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-max (rightPair X R ((z.1,ω),h+(q:ℝ)-z.1,ν z.2)) 0)) *
    physicalRate α j u (ν z.2) (h+(q:ℝ)-z.1) z.1 ω ∂P

theorem forwardRead_meas (ha : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (ν : E → FiniteMeasure ℝ) (hν : Measurable ν) (R q : ℝ≥0) (α j h : ℝ) :
    Measurable (forwardRead P B X u ν R q α j h) := by
  let Z := (ℝ≥0 × E) × Ω
  have hlag : Measurable (fun z : Z => h+(q:ℝ)-z.1.1) :=
    measurable_const.sub (measurable_coe_nnreal_real.comp measurable_fst.fst)
  have hmap : Measurable (fun z : Z => ((z.1.1,z.2),h+(q:ℝ)-z.1.1,ν z.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk (hlag.prodMk (hν.comp measurable_fst.snd))
  have hp : Measurable (fun z : Z => rightPair X R ((z.1.1,z.2),h+(q:ℝ)-z.1.1,ν z.1.2)) := by
    change Measurable (fun z : Z => rightPair X R
      ((z.1.1,z.2),h+(q:ℝ)-z.1.1,ν z.1.2))
    exact @Measurable.comp _ _ _ _ _ _ (rightPair X R)
      (fun z : Z => ((z.1.1,z.2),h+(q:ℝ)-z.1.1,ν z.1.2))
      (rightPair_meas ha R) hmap
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hU' : Measurable (fun p : Z × ℝ => (u p.1.1.1 p.1.2 p.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hU.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd))
  have hH : Measurable (fun p : Z × ℝ => HeatStart.evolve (ν p.1.1.2) (h+(q:ℝ)-p.1.1.1) p.2) :=
    Absorption.joint_heat.comp ((hν.comp measurable_fst.fst.snd).prodMk
      ((hlag.comp measurable_fst).prodMk measurable_snd))
  have hm : Measurable (fun z : Z => physicalRate α j u (ν z.1.2) (h+(q:ℝ)-z.1.1) z.1.1 z.2) :=
    ((hH.pow_const α).mul (hU'.pow_const j)).ennreal_ofReal.lintegral_prod_right'
  exact (((hp.max measurable_const).neg.exp.ennreal_ofReal).mul hm).lintegral_prod_right'

theorem forwardRead_eq (hc : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (ν : E → FiniteMeasure ℝ) (R q : ℝ≥0) (α j h : ℝ) (z : ℝ≥0 × E)
    (hz : z.1 ≤ q) (hq : q ≤ R) (hh : 0 < h) :
    forwardRead P B X u ν R q α j h z =
      ∫⁻ ω in B, laplacePair (h+(q:ℝ)-z.1) (X z.1 ω) (ν z.2) *
        physicalRate α j u (ν z.2) (h+(q:ℝ)-z.1) z.1 ω ∂P := by
  unfold forwardRead laplacePair
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hc] with ω hcad
  have hl : 0 < h+(q:ℝ)-z.1 := by linarith [NNReal.coe_le_coe.mpr hz]
  rw [rightPair_eq hcad (hz.trans hq) hl,max_eq_left (pair_nonneg _ _ _)]

/-- One original forward cell integrated in the independent dual sample
and changed back to the reflected physical time coordinate. -/
theorem forward_cell_reflect (ha : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun a => X a ω))
    (hu : Paths.PredictableField F.predictable u)
    (ν : E → FiniteMeasure ℝ) (hν : Measurable ν)
    (R s t : ℝ≥0) (hst : s≤t) (htR : t≤R) (α j h : ℝ) (hh : 0 < h) :
    (∫⁻ ζ in A, physicalForwardPayment (P:=P) α j X u (R-t) (R-s) B h (ν ζ) ∂Q) =
      ∫⁻ a in Ioc (s:ℝ) (t:ℝ), ∫⁻ ζ in A,
        forwardRead P B X u ν R (R-s) α j h ((R-a).toNNReal,ζ) ∂Q := by
  let p := R-t
  let q := R-s
  let g := forwardRead P B X u ν R q α j h
  have hqR : q≤R := tsub_le_self
  have hg := forwardRead_meas (P:=P) (B:=B) ha hu ν hν R q α j h
  have hcell (ζ : E) : physicalForwardPayment (P:=P) α j X u p q B h (ν ζ) =
      ∫⁻ r in Ioc p q, g (r,ζ) ∂timeMeasure := by
    unfold physicalForwardPayment
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (forwardRead_eq (B:=B) hc ν R q α j h (r,ζ) hr.2 hqR hh).symm
  change (∫⁻ ζ in A,physicalForwardPayment (P:=P) α j X u p q B h (ν ζ) ∂Q) = _
  simp only [hcell]
  have hswap := lintegral_lintegral_swap (μ:=Q.restrict A) (ν:=timeMeasure.restrict (Ioc p q))
    (f:=fun ζ r => g (r,ζ)) (hg.comp measurable_swap).aemeasurable
  rw [hswap]
  have htime := time_comap_cell p q (fun a => ∫⁻ ζ in A, g (a.toNNReal,ζ) ∂Q)
  simp only [Real.toNNReal_coe] at htime
  rw [← htime]
  have hpr : (p:ℝ) = (R:ℝ)-t := NNReal.coe_sub htR
  have hqr : (q:ℝ) = (R:ℝ)-s := NNReal.coe_sub (hst.trans htR)
  rw [hpr,hqr,reflect_lintegral_cell (R:ℝ) (s:ℝ) (t:ℝ)]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.forwardRead_meas
#print axioms G04.Dual.Grid.forwardRead_eq
#print axioms G04.Dual.Grid.forward_cell_reflect
