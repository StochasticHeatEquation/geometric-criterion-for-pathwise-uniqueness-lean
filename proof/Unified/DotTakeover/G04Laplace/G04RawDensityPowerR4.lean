import Unified.DotTakeover.G04Laplace.G04ZeroWeightActualR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid

variable {E : Type} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mE} {V : Paths.Process E} {v : Paths.Field E}
    {η σ : E → WithTop ℝ≥0} {T : ℝ≥0} {α γ ε L C : ℝ}
    {μ : Iterate.Space} {J : E → List Hit} {b : Branch}

theorem physical_field_meas (hv : Paths.PredictableField G.predictable v) (ζ : E) :
    Measurable (fun p : ℝ × ℝ => (v p.1.toNNReal ζ p.2:ℝ)) := by
  have hm : Measurable (fun z : (ℝ≥0 × E) × ℝ => v z.1.1 z.1.2 z.2) :=
    hv.mono (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  exact measurable_coe_nnreal_real.comp
    (hm.comp ((measurable_fst.real_toNNReal.prodMk measurable_const).prodMk measurable_snd))

theorem occ_power_iterated (hv : Paths.PredictableField G.predictable v) (ζ : E) :
    occ α v σ T ζ univ =
      ∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), ∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α) := by
  unfold occ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← Measure.prod_restrict,Measure.restrict_univ]
  exact lintegral_prod _ ((physical_field_meas hv ζ).pow_const _).ennreal_ofReal.aemeasurable

theorem raw_density_power_ae (raw : Raw Q G μ V v η J α γ b ε L C T) :
    let σ := first η T α v C
    ∀ᵐ ζ ∂Q, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (endTime T σ ζ:ℝ)),
      (Function.leftLim (fun t => V t ζ) s.toNNReal).toMeasure =
          volume.withDensity (fun x => ENNReal.ofReal (v s.toNNReal ζ x:ℝ)) ∧
      Integrable (fun x => (v s.toNNReal ζ x:ℝ)) ∧ Integrable (fun x => (v s.toNNReal ζ x:ℝ)^α) := by
  intro σ
  filter_upwards [raw.density] with ζ hd
  have hcap : occ α v σ T ζ univ ≤ ENNReal.ofReal C := first_cap (η:=η) (T:=T) (v:=v) (B:=C) (zero_lt_one.trans raw.alpha.1).le ζ
  rw [occ_power_iterated raw.predictable ζ] at hcap
  have hmeas : Measurable (fun s : ℝ => ∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α) ∂volume) :=
    ((physical_field_meas raw.predictable ζ).pow_const α).ennreal_ofReal.lintegral_prod_right' (ν:=(volume:Measure ℝ))
  have hfin : (∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), ∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap
  filter_upwards [hd,ae_lt_top hmeas hfin] with s hds hsi
  have hgm : Measurable (fun x => (v s.toNNReal ζ x:ℝ)) := (physical_field_meas raw.predictable ζ).comp measurable_prodMk_left
  have he := hds.trans (density_ofReal_eq _)
  refine ⟨he,density_integrable_real (fun _ => NNReal.coe_nonneg _) hgm he,?_⟩
  exact (lintegral_ofReal_ne_top_iff_integrable (hgm.pow_const α).aestronglyMeasurable
    (ae_of_all _ fun x => Real.rpow_nonneg (NNReal.coe_nonneg _) _)).mp hsi.ne

theorem raw_occ_density_power (raw : Raw Q G μ V v η J α γ b ε L C T) :
    let σ := first η T α v C
    ∀ᵐ ζ ∂Q, ∀ᵐ p ∂occ α v σ T ζ,
      (Function.leftLim (fun t => V t ζ) p.1.toNNReal).toMeasure =
          volume.withDensity (fun x => ENNReal.ofReal (v p.1.toNNReal ζ x:ℝ)) ∧
      Integrable (fun x => (v p.1.toNNReal ζ x:ℝ)) ∧ Integrable (fun x => (v p.1.toNNReal ζ x:ℝ)^α) := by
  intro σ
  filter_upwards [raw_density_power_ae raw] with ζ hz
  have hprod := (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc (0:ℝ) (endTime T σ ζ:ℝ)))
    (ν:=(volume:Measure ℝ))).ae hz
  unfold occ
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  exact hprod

end G04.Dual.Grid
#print axioms G04.Dual.Grid.physical_field_meas
#print axioms G04.Dual.Grid.occ_power_iterated
#print axioms G04.Dual.Grid.raw_density_power_ae
#print axioms G04.Dual.Grid.raw_occ_density_power
