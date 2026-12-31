import Unified.DotTakeover.G04Laplace.G04FixedHeatZeroR2
import Unified.DotTakeover.G04Laplace.G04DualOccAER2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {α q K : ℝ}
    {R T : ℝ≥0} {v : Paths.Field E} {σ : E → WithTop ℝ≥0}

def heatReflectRead (X : Paths.Process Ω) (R : ℝ≥0) (δ : ℝ) (z : (ℝ × ℝ) × Ω) : ℝ :=
  liminf (fun n => HeatStart.evolve (rightState X R n (((R:ℝ)-z.1.1).toNNReal,z.2)) δ z.1.2) atTop

theorem heatReflectRead_meas (ha : Adapted F X) (δ : ℝ) :
    Measurable (heatReflectRead X R δ) := by
  apply Measurable.liminf
  intro n
  have hmap : Measurable (fun z : (ℝ × ℝ) × Ω => (((R:ℝ)-z.1.1).toNNReal,z.2)) :=
    (measurable_const.sub measurable_fst.fst).real_toNNReal.prodMk measurable_snd
  exact Absorption.joint_heat.comp (((rightState_meas ha R n).comp hmap).prodMk
    (measurable_const.prodMk measurable_fst.snd))

theorem heatReflectRead_eq {ω : Ω} (hc : IsCadlag (fun t => X t ω))
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) {δ : ℝ} (hd : 0 < δ) :
    heatReflectRead X R δ (p,ω) = HeatStart.evolve (X ((R:ℝ)-p.1).toNNReal ω) δ p.2 := by
  let t := ((R:ℝ)-p.1).toNNReal
  have ht : t ≤ R := Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ hp)
  have hX : Tendsto (fun n => X (min R (Lock.upper n t)) ω) atTop (𝓝 (X t ω)) :=
    (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous t)).tendsto.comp (Lock.approach R t ht)
  exact (evolve_tendsto hd tendsto_const_nhds hX p.2).liminf_eq

theorem reflected_heat_occ_zeroLag (path : Paths.PathData P F α μ X u) (hTR : T < R) (ζ : E) :
    ∀ᵐ p ∂occ α v σ T ζ, ∀ᵐ ω ∂P,
      Tendsto (fun n => HeatStart.evolve (X ((R:ℝ)-p.1).toNNReal ω) (zeroLag n) p.2) atTop
        (𝓝 (u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)) := by
  let U (z : (ℝ × ℝ) × Ω) := (u ((R:ℝ)-z.1.1).toNNReal z.2 z.1.2:ℝ)
  have hu : Measurable U := by
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
      path.predictable.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
    exact measurable_coe_nnreal_real.comp (hm.comp
      (((measurable_const.sub measurable_fst.fst).real_toNNReal.prodMk measurable_snd).prodMk measurable_fst.snd))
  let A : Set ((ℝ × ℝ) × Ω) := {z | Tendsto (fun n => heatReflectRead X R (zeroLag n) z) atTop (𝓝 (U z))}
  have hA : MeasurableSet A := measurableSet_tendsto_fun (fun n => heatReflectRead_meas path.adapted (zeroLag n)) hu
  let bad (p : ℝ × ℝ) := P (Prod.mk p ⁻¹' Aᶜ)
  have hbad : Measurable bad := measurable_measure_prodMk_left hA.compl
  have hprob : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ x ∂volume, bad (s,x) = 0 := by
    filter_upwards [reflected_heat_zeroLag path hTR,ae_restrict_mem measurableSet_Ioc] with s hs hss
    filter_upwards [hs] with x hx
    have he : ∀ᵐ ω ∂P, ((s,x),ω) ∈ A := by
      filter_upwards [hx,path.cadlag] with ω hω hc
      change Tendsto (fun n => heatReflectRead X R (zeroLag n) ((s,x),ω)) atTop (𝓝 (U ((s,x),ω)))
      simpa only [U,heatReflectRead_eq hc (s,x) hss.1.le (zeroLag_pos _)] using hω
    exact ae_iff.mp he
  have hprob' := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hbad measurable_const)).mpr hprob
  filter_upwards [(CompareBound.occupation_ac (α:=α) (v:=v) (σ:=σ) (T:=T) ζ).ae_le hprob',
    occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ] with p hp hpp
  have he : ∀ᵐ ω ∂P, (p,ω) ∈ A := ae_iff.mpr hp
  filter_upwards [he,path.cadlag] with ω hω hc
  simpa only [A,mem_setOf_eq,U,heatReflectRead_eq hc p hpp.1.le (zeroLag_pos _)] using hω

theorem reflected_moment_occ (hu : Paths.PredictableField F.predictable u) (hTR : T ≤ R)
    (hq : 0 ≤ q)
    (hm : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K) (ζ : E) :
    ∀ᵐ p ∂occ α v σ T ζ,
      (∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-p.1).toNNReal ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) ∧
      (∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)^q) ∂P) ≤ ENNReal.ofReal K := by
  have htime := reflected_density_moment hu hTR hq hm
  have hU : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    hu.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hu' : Measurable (fun z : (ℝ × ℝ) × Ω => (u ((R:ℝ)-z.1.1).toNNReal z.2 z.1.2:ℝ)) :=
    measurable_coe_nnreal_real.comp (hU.comp
      (((measurable_const.sub measurable_fst.fst).real_toNNReal.prodMk measurable_snd).prodMk measurable_fst.snd))
  have hmeas : Measurable (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal ((u ((R:ℝ)-p.1).toNNReal ω p.2:ℝ)^q) ∂P) :=
    (hu'.pow_const _).ennreal_ofReal.lintegral_prod_right'
  have hp := (Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas measurable_const)).mpr htime
  have htime' := (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc (0:ℝ) (T:ℝ)))
    (ν:=(volume:Measure ℝ))).ae htime
  exact (CompareBound.occupation_ac (α:=α) (v:=v) (σ:=σ) (T:=T) ζ).ae_le (htime'.and hp)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.heatReflectRead_meas
#print axioms G04.Dual.Grid.heatReflectRead_eq
#print axioms G04.Dual.Grid.reflected_heat_occ_zeroLag
#print axioms G04.Dual.Grid.reflected_moment_occ
