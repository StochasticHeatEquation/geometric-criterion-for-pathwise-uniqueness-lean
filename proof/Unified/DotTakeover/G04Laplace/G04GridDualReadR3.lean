import Unified.DotTakeover.G04Laplace.G04FiniteKernelR1
import Unified.DotTakeover.G04Laplace.G04GridMeasR4
import Unified.DotTakeover.G04Laplace.G04GridDualRateR2
import Unified.DotTakeover.G04Laplace.G04SymbolContR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth Weights ArcTest SourceR2

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mE} {V : Paths.Process E} {v : Paths.Field E}
    {σ : E → WithTop ℝ≥0} {T : ℝ≥0} {α ε : ℝ} {b : Branch} {A : Set E} {B : Set Ω}

def occFinite (α : ℝ) (v : Paths.Field E) (σ : E → WithTop ℝ≥0) (T : ℝ≥0)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ)) (ζ : E) : FiniteMeasure (ℝ × ℝ) :=
  ⟨occ α v σ T ζ,hf ζ⟩

theorem occFinite_meas (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ)) :
    Measurable (occFinite α v σ T hf) := by
  have hm : Measurable (fun ζ => occ α v σ T ζ) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    let g : E × (ℝ × ℝ) → ℝ≥0∞ := fun z => S.indicator (fun _ => 1) z.2
    have hg : Measurable g := (measurable_const.indicator hS).comp measurable_snd
    have he : (fun ζ => ∫⁻ p, g (ζ,p) ∂occ α v σ T ζ) = fun ζ => occ α v σ T ζ S := by
      funext ζ
      exact lintegral_indicator_one hS
    rw [← he]
    exact occ_lintegral_meas hv hs g hg
  exact hm.subtype_mk

/-- Predictable left-pair representative of the physical dual generator
against the actual independent forward state. -/
def dualRead (V : Paths.Process E) (ν : Ω → FiniteMeasure ℝ) (b : Branch)
    (ε h : ℝ) (t : ℝ≥0) (z : (Ω × E) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-max (leftPair V ((z.2.1.toNNReal,z.1.2),h+(t:ℝ)-z.2.1,ν z.1.1)) 0)) *
    ENNReal.ofReal (b.symbol ε (max (HeatStart.evolve (ν z.1.1) (h+(t:ℝ)-z.2.1) z.2.2) 0))

theorem dualRead_meas (ha : Adapted G V) (ν : Ω → FiniteMeasure ℝ) (hν : Measurable ν)
    (b : Branch) (he : 0 < ε) (h : ℝ) (t : ℝ≥0) :
    Measurable (dualRead V ν b ε h t) := by
  let Z := (Ω × E) × (ℝ × ℝ)
  have hlag : Measurable (fun z : Z => h+(t:ℝ)-z.2.1) :=
    measurable_const.sub measurable_snd.fst
  have hmap : Measurable (fun z : Z => ((z.2.1.toNNReal,z.1.2),h+(t:ℝ)-z.2.1,ν z.1.1)) :=
    (measurable_snd.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk
      (hlag.prodMk (hν.comp measurable_fst.fst))
  have hleft : Measurable (leftPair V) :=
    (leftPair_pred ha).mono (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  have hp : Measurable (fun z : Z => leftPair V ((z.2.1.toNNReal,z.1.2),h+(t:ℝ)-z.2.1,ν z.1.1)) :=
    @Measurable.comp _ _ _ _ _ _ (leftPair V)
      (fun z : Z => ((z.2.1.toNNReal,z.1.2),h+(t:ℝ)-z.2.1,ν z.1.1)) hleft hmap
  have hh : Measurable (fun z : Z => HeatStart.evolve (ν z.1.1) (h+(t:ℝ)-z.2.1) z.2.2) :=
    Absorption.joint_heat.comp ((hν.comp measurable_fst.fst).prodMk (hlag.prodMk measurable_snd.snd))
  exact ((hp.max measurable_const).neg.exp.ennreal_ofReal).mul ((symbol_clipped_meas b he).comp hh).ennreal_ofReal

theorem dualRead_eq {ζ : E} (hc : IsCadlag (fun a => V a ζ)) (ν : Ω → FiniteMeasure ℝ)
    (b : Branch) (ε h : ℝ) (hh : 0 < h) (s t : ℝ≥0) (ω : Ω) (p : ℝ × ℝ)
    (hp : p ∈ slab s t) :
    dualRead V ν b ε h t ((ω,ζ),p) =
      laplacePair (h+(t:ℝ)-p.1) (Function.leftLim (fun a => V a ζ) p.1.toNNReal) (ν ω) *
      ENNReal.ofReal (b.symbol ε (HeatStart.evolve (ν ω) (h+(t:ℝ)-p.1) p.2)) := by
  have hp0 : 0 < p.1 := (NNReal.coe_nonneg s).trans_lt hp.1.1
  have hlag : 0 < h+(t:ℝ)-p.1 := by linarith [hp.1.2]
  unfold dualRead laplacePair
  rw [leftPair_eq hc (Real.toNNReal_pos.mpr hp0) hlag,max_eq_left (pair_nonneg _ _ _),
    max_eq_left (HeatStart.nonneg _ _ _)]

/-- Exact Fubini order change for one actual dual physical generator cell,
using the real finite stopped occupation measure. -/
theorem dual_cell_fubini (ha : Adapted G V) (hc : ∀ᵐ ζ ∂Q, IsCadlag (fun a => V a ζ))
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ))
    (ν : Ω → FiniteMeasure ℝ) (hν : Measurable ν) (hA : MeasurableSet A)
    (b : Branch) (he : 0 < ε) (h : ℝ) (hh : 0 < h) (s t : ℝ≥0) :
    (∫⁻ ω in B, physicalDualPayment (Q:=Q) b ε α V v σ T s t A h (ν ω) ∂P) =
      ∫⁻ ζ in A, ∫⁻ p in slab s t, ∫⁻ ω in B, dualRead V ν b ε h t ((ω,ζ),p) ∂P
        ∂occ α v σ T ζ ∂Q := by
  let g := dualRead V ν b ε h t
  have hg := dualRead_meas ha ν hν b he h t
  have hread (ω : Ω) : physicalDualPayment (Q:=Q) b ε α V v σ T s t A h (ν ω) =
      ∫⁻ ζ in A, ∫⁻ p in slab s t, g ((ω,ζ),p) ∂occ α v σ T ζ ∂Q := by
    unfold physicalDualPayment
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hc] with ζ hcad
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (slab_meas s t)] with p hp
    exact (dualRead_eq hcad ν b ε h hh s t ω p hp).symm
  simp only [hread]
  let U : Set ((Ω × E) × (ℝ × ℝ)) := Prod.snd ⁻¹' slab s t
  have hU : MeasurableSet U := measurable_snd (slab_meas s t)
  have hOcc : Measurable (fun z : Ω × E => occFinite α v σ T hf z.2) :=
    (occFinite_meas hv hs hf).comp measurable_snd
  have hm := finiteKernel_lintegral_meas_general
    (fun z : Ω × E => occFinite α v σ T hf z.2) hOcc (U.indicator g) (hg.indicator hU)
  have hme : Measurable (fun z : Ω × E => ∫⁻ p in slab s t, g (z,p) ∂occ α v σ T z.2) := by
    convert hm using 1
    funext z
    change _ = ∫⁻ p, U.indicator g (z,p) ∂occ α v σ T z.2
    rw [← lintegral_indicator (slab_meas s t)]
    apply lintegral_congr
    intro p
    by_cases hp : p ∈ slab s t
    · have hp' : (z,p) ∈ U := hp
      rw [indicator_of_mem hp,indicator_of_mem hp']
    · have hp' : (z,p) ∉ U := hp
      rw [indicator_of_notMem hp,indicator_of_notMem hp']
  have hswap := lintegral_lintegral_swap (μ:=P.restrict B) (ν:=Q.restrict A)
    (f:=fun ω ζ => ∫⁻ p in slab s t, g ((ω,ζ),p) ∂occ α v σ T ζ) hme.aemeasurable
  rw [hswap]
  apply lintegral_congr
  intro ζ
  let : IsFiniteMeasure (occ α v σ T ζ) := hf ζ
  have hmζ : Measurable (fun z : Ω × (ℝ × ℝ) => g ((z.1,ζ),z.2)) :=
    hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact lintegral_lintegral_swap (μ:=P.restrict B) (ν:=(occ α v σ T ζ).restrict (slab s t))
    (f:=fun ω p => g ((ω,ζ),p)) hmζ.aemeasurable

end G04.Dual.Grid
#print axioms G04.Dual.Grid.occFinite_meas
#print axioms G04.Dual.Grid.dualRead_meas
#print axioms G04.Dual.Grid.dualRead_eq
#print axioms G04.Dual.Grid.dual_cell_fubini
