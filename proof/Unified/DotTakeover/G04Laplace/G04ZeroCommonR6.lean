import Unified.DotTakeover.G04Laplace.G04ForwardZeroR3
import Unified.DotTakeover.G04Laplace.G04SpatialWeightedR1
import Unified.DotTakeover.G04Laplace.G04RawDensityPowerR4
import Unified.DotTakeover.G04Laplace.G04DualZeroR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    {u : Paths.Field Ω} {v : Paths.Field E} {σ : E → WithTop ℝ≥0}
    {R T : ℝ≥0} {B : Set Ω} {α j : ℝ}

def physicalZeroWeight (u : Paths.Field Ω) (v : Paths.Field E) (R : ℝ≥0)
    (s : ℝ) (ζ : E) (ω : Ω) : ℝ :=
  zeroLaplace (fun z => (u ((R:ℝ)-s).toNNReal z.1 z.2:ℝ))
    (fun x => (v s.toNNReal ζ x:ℝ)) ω

theorem physicalZeroWeight_meas (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) :
    Measurable (fun z : (E × ℝ) × Ω => physicalZeroWeight u v R z.1.2 z.1.1 z.2) := by
  let Z := ((E × ℝ) × Ω) × ℝ
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hV : Measurable (fun z : (ℝ≥0 × E) × ℝ => v z.1.1 z.1.2 z.2) :=
    hv.mono (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  have hu' : Measurable (fun z : Z => (u ((R:ℝ)-z.1.1.2).toNNReal z.1.2 z.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hU.comp
      (((measurable_const.sub measurable_fst.fst.snd).real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd))
  have hv' : Measurable (fun z : Z => (v z.1.1.2.toNNReal z.1.1.1 z.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hV.comp
      ((measurable_fst.fst.snd.real_toNNReal.prodMk measurable_fst.fst.fst).prodMk measurable_snd))
  exact ((hu'.mul hv').ennreal_ofReal.lintegral_prod_right' (ν:=(volume:Measure ℝ))).ennreal_toReal.neg.exp

theorem physicalZeroWeight_bounds (s : ℝ) (ζ : E) (ω : Ω) :
    physicalZeroWeight u v R s ζ ω ∈ Icc (0:ℝ) 1 := zeroLaplace_bounds _ _ _

def zeroForwardPhysical (P : Measure Ω) (Q : Measure E) (B : Set Ω)
    (u : Paths.Field Ω) (v : Paths.Field E) (σ : E → WithTop ℝ≥0)
    (R T : ℝ≥0) (α j : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then
    zeroForwardRead P B u ((R:ℝ)-s).toNNReal (fun x => (v s.toNNReal ζ x:ℝ)) α j
    else 0 ∂Q

def physicalUncutRead (P : Measure Ω) (B : Set Ω) (u : Paths.Field Ω) (v : Paths.Field E)
    (R : ℝ≥0) (j : ℝ) (ζ : E) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in B, ENNReal.ofReal (physicalZeroWeight u v R p.1 ζ ω *
    (u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)^j) ∂P

theorem zeroForwardRead_joint_meas (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) :
    Measurable (fun z : E × ℝ => zeroForwardRead P B u ((R:ℝ)-z.2).toNNReal
      (fun x => (v z.2.toNNReal z.1 x:ℝ)) α j) := by
  let Z := ((E × ℝ) × Ω) × ℝ
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hV : Measurable (fun z : (ℝ≥0 × E) × ℝ => v z.1.1 z.1.2 z.2) :=
    hv.mono (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  have hu' : Measurable (fun z : Z => (u ((R:ℝ)-z.1.1.2).toNNReal z.1.2 z.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hU.comp
      (((measurable_const.sub measurable_fst.fst.snd).real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd))
  have hv' : Measurable (fun z : Z => (v z.1.1.2.toNNReal z.1.1.1 z.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hV.comp
      ((measurable_fst.fst.snd.real_toNNReal.prodMk measurable_fst.fst.fst).prodMk measurable_snd))
  have hm := (((hv'.pow_const α).mul (hu'.pow_const j)).ennreal_ofReal).lintegral_prod_right' (ν:=(volume:Measure ℝ))
  exact (((physicalZeroWeight_meas hu hv).ennreal_ofReal).mul hm).lintegral_prod_right' (ν:=P.restrict B)

theorem physicalUncutRead_meas (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) :
    Measurable (fun z : E × (ℝ × ℝ) => physicalUncutRead P B u v R j z.1 z.2) := by
  let Z := (E × (ℝ × ℝ)) × Ω
  let Φ (z : Z) : (E × ℝ) × Ω := ((z.1.1,z.1.2.1),z.2)
  let Ψ (z : Z) : (ℝ≥0 × Ω) × ℝ := ((((R:ℝ)-z.1.2.1).toNNReal,z.2),z.1.2.2)
  have hΦ : Measurable Φ := (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd
  have hΨ : Measurable Ψ := ((measurable_const.sub measurable_fst.snd.fst).real_toNNReal.prodMk measurable_snd).prodMk measurable_fst.snd.snd
  have hw : Measurable (fun z : Z => physicalZeroWeight u v R (Φ z).1.2 (Φ z).1.1 (Φ z).2) :=
    @Measurable.comp _ _ _ _ _ _ (fun w : (E × ℝ) × Ω => physicalZeroWeight u v R w.1.2 w.1.1 w.2)
      Φ (physicalZeroWeight_meas (u:=u) (v:=v) (R:=R) hu hv) hΦ
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (u z.1.1 z.1.2 z.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl)
  have hU' : Measurable (fun z : Z => (u (Ψ z).1.1 (Ψ z).1.2 (Ψ z).2:ℝ)) :=
    @Measurable.comp _ _ _ _ _ _ (fun z : (ℝ≥0 × Ω) × ℝ => (u z.1.1 z.1.2 z.2:ℝ)) Ψ hU hΨ
  let g (z : Z) := ENNReal.ofReal (physicalZeroWeight u v R (Φ z).1.2 (Φ z).1.1 (Φ z).2 *
      (u (Ψ z).1.1 (Ψ z).1.2 (Ψ z).2:ℝ)^j)
  have hg : Measurable g := (hw.mul (hU'.pow_const j)).ennreal_ofReal
  change Measurable (fun z : E × (ℝ × ℝ) => ∫⁻ ω in B, g (z,ω) ∂P)
  exact hg.lintegral_prod_right' (ν:=P.restrict B)

theorem zeroForwardRead_spatial (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) (ζ : E) (s : ℝ) :
    zeroForwardRead P B u ((R:ℝ)-s).toNNReal (fun x => (v s.toNNReal ζ x:ℝ)) α j =
      ∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α)*physicalUncutRead P B u v R j ζ (s,x) := by
  let W (ω : Ω) := ENNReal.ofReal (physicalZeroWeight u v R s ζ ω)
  let G' (x : ℝ) := ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α)
  let U (z : Ω × ℝ) := ENNReal.ofReal ((u ((R:ℝ)-s).toNNReal z.1 z.2:ℝ)^j)
  have hV : Measurable (fun x => (v s.toNNReal ζ x:ℝ)) :=
    (physical_field_meas hv ζ).comp measurable_prodMk_left
  have hU : Measurable U := ((field_slice_meas hu ((R:ℝ)-s).toNNReal).pow_const j).ennreal_ofReal
  have hW : Measurable W := ((physicalZeroWeight_meas (u:=u) (v:=v) (R:=R) hu hv).comp
    (show Measurable (fun ω : Ω => ((ζ,s),ω)) from measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hG : Measurable G' := (hV.pow_const α).ennreal_ofReal
  have he := lintegral_weighted_spatial (P:=P) (B:=B) (M:=(volume:Measure ℝ)) W G' U hW hG hU
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
  have h₁ (ω : Ω) (x : ℝ) : ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α*(u ((R:ℝ)-s).toNNReal ω x:ℝ)^j) =
      G' x*U (ω,x) := ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have h₂ (ω : Ω) (x : ℝ) : ENNReal.ofReal (physicalZeroWeight u v R s ζ ω*(u ((R:ℝ)-s).toNNReal ω x:ℝ)^j) =
      W ω*U (ω,x) := ENNReal.ofReal_mul (physicalZeroWeight_bounds (u:=u) (v:=v) (R:=R) s ζ ω).1
  change (∫⁻ ω in B, W ω*(∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α*(u ((R:ℝ)-s).toNNReal ω x:ℝ)^j) ∂volume) ∂P) =
      ∫⁻ x, G' x*(∫⁻ ω in B, ENNReal.ofReal (physicalZeroWeight u v R s ζ ω*(u ((R:ℝ)-s).toNNReal ω x:ℝ)^j) ∂P)
  simp_rw [h₁,h₂]
  exact he

end G04.Dual.Grid
#print axioms G04.Dual.Grid.physicalZeroWeight_meas
#print axioms G04.Dual.Grid.zeroForwardRead_joint_meas
#print axioms G04.Dual.Grid.physicalUncutRead_meas
#print axioms G04.Dual.Grid.zeroForwardRead_spatial
