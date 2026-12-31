import Unified.DotTakeover.G04Laplace.G04RawDensityPowerR4
open MeasureTheory Set Filter Unified SheTheorem G17Closed.Conditional
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
namespace G04.Dual.Grid

variable {E : Type} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mE} {V : Paths.Process E} {v : Paths.Field E}
    {η σ : E → WithTop ℝ≥0} {T : ℝ≥0} {α γ ε L C : ℝ}
    {μ : FiniteMeasure ℝ} {J : E → List Hit} {b : Branch} [G.IsRightContinuous]

def jointDualField (v : Paths.Field E) (z : (E × ℝ) × ℝ) : ℝ :=
    (v z.1.2.toNNReal z.1.1 z.2:ℝ)

theorem jointDualField_meas (hv : Paths.PredictableField G.predictable v) :
    Measurable (jointDualField v) := by
  have hm : Measurable (fun z : (ℝ≥0 × E) × ℝ => v z.1.1 z.1.2 z.2) :=
    hv.mono (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  exact measurable_coe_nnreal_real.comp
    (hm.comp ((measurable_fst.snd.real_toNNReal.prodMk measurable_fst.fst).prodMk measurable_snd))

def dualDensityMeasure (v : Paths.Field E) (p : E × ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (jointDualField v (p,x)))

theorem dualDensityMeasure_meas (hv : Paths.PredictableField G.predictable v) :
    Measurable (dualDensityMeasure v) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [dualDensityMeasure,withDensity_apply _ hA]
  exact (jointDualField_meas hv).ennreal_ofReal.lintegral_prod_right' (ν:=volume.restrict A)

def dualDensityFinite (v : Paths.Field E) (p : E × ℝ) : FiniteMeasure ℝ :=
  if h : dualDensityMeasure v p univ ≠ ∞ then
    ⟨dualDensityMeasure v p,⟨lt_top_iff_ne_top.mpr h⟩⟩ else 0

theorem dualDensityFinite_meas (hv : Paths.PredictableField G.predictable v) :
    Measurable (dualDensityFinite v) := by
  have hm := dualDensityMeasure_meas hv
  have hS : MeasurableSet {p : E × ℝ | dualDensityMeasure v p univ ≠ ∞} :=
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const).compl
  let f (p : E × ℝ) : Measure ℝ := if dualDensityMeasure v p univ ≠ ∞ then dualDensityMeasure v p else 0
  have hf : Measurable f := Measurable.ite hS hm measurable_const
  have he : (fun p => (dualDensityFinite v p).toMeasure) = f := by
    funext p
    by_cases hp : dualDensityMeasure v p univ ≠ ∞
    · simp [dualDensityFinite,f,hp]
    · simp [dualDensityFinite,f,hp]
  exact (he ▸ hf).subtype_mk

theorem raw_density_time_first (raw : Raw Q G μ V v η J α γ b ε L C T) :
    let σ := first η T α v C
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ζ ∂Q,
      (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ →
      (Function.leftLim (fun t => V t ζ) s.toNNReal).toMeasure =
          volume.withDensity (fun x => ENNReal.ofReal (v s.toNNReal ζ x:ℝ)) ∧
      Integrable (fun x => (v s.toNNReal ζ x:ℝ)) ∧ Integrable (fun x => (v s.toNNReal ζ x:ℝ)^α) := by
  intro σ
  obtain ⟨Y,hY,hy,he⟩ := cadlag_version Q V (fun s => (raw.adapted s).mono (G.le _) le_rfl) raw.paths
  obtain ⟨test,hsep⟩ := separating_tests
  let M := dualDensityMeasure v
  let N := dualDensityFinite v
  let LL (p : E × ℝ) := Function.leftLim (fun t => Y t p.1) p.2.toNNReal
  let k (p : E × ℝ) := ∫⁻ x, ENNReal.ofReal ((jointDualField v (p,x))^α)
  let alive (p : E × ℝ) := (p.2.toNNReal:WithTop ℝ≥0) ≤ σ p.1
  let valid (p : E × ℝ) := M p univ ≠ ∞ ∧ k p ≠ ∞ ∧ ∀ i, (∫ y, test i y ∂(LL p).toMeasure) = ∫ y, test i y ∂(N p).toMeasure
  have hm := dualDensityMeasure_meas raw.predictable
  have hn := dualDensityFinite_meas raw.predictable
  have hk : Measurable k := ((jointDualField_meas raw.predictable).pow_const _).ennreal_ofReal.lintegral_prod_right'
  have hvalid : MeasurableSet {p | valid p} := by
    have h1 : MeasurableSet {p : E × ℝ | M p univ ≠ ∞} :=
      (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const).compl
    have h2 : MeasurableSet {p | k p ≠ ∞} := (measurableSet_eq_fun hk measurable_const).compl
    have h3 : MeasurableSet {p | ∀ i, (∫ y, test i y ∂(LL p).toMeasure) = ∫ y, test i y ∂(N p).toMeasure} := by
      rw [show {p | ∀ i, (∫ y, test i y ∂(LL p).toMeasure) = ∫ y, test i y ∂(N p).toMeasure} =
        ⋂ i : ℕ, {p | (∫ y, test i y ∂(LL p).toMeasure) = ∫ y, test i y ∂(N p).toMeasure} by ext p; simp]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun (left_joint Y hY hy (test i))
        ((pairing_measurable (test i)).comp hn)
    exact h1.inter (h2.inter h3)
  have halive : MeasurableSet {p | 0 < p.2 ∧ alive p} := by
    have hm' : Measurable (fun p : E × ℝ => (p.2.toNNReal,p.1)) :=
      measurable_snd.real_toNNReal.prodMk measurable_fst
    have h0 : MeasurableSet {p : ℝ≥0 × E | 0 < p.1 ∧ (p.1:WithTop ℝ≥0) ≤ σ p.2} :=
      (predictable_le_ambient G) _ (predictable_stochasticInterval raw.stopped.stopping)
    convert hm' h0 using 1
    ext p
    exact (Real.toNNReal_pos).symm.and Iff.rfl
  have hevent : MeasurableSet {p | 0 < p.2 ∧ alive p → valid p} := by
    rw [show {p | 0 < p.2 ∧ alive p → valid p} = {p | 0 < p.2 ∧ alive p}ᶜ ∪ {p | valid p} by
      ext p; simp [imp_iff_not_or]]
    exact halive.compl.union hvalid
  have hζ : ∀ᵐ ζ ∂Q, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 < s ∧ alive (ζ,s) → valid (ζ,s) := by
    filter_upwards [raw_density_power_ae raw,he] with ζ hd hYV
    have hd' := ae_imp_of_ae_restrict hd
    filter_upwards [ae_restrict_of_ae hd',ae_restrict_mem measurableSet_Ioc] with s hs hst
    intro hz
    have hT' : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hst.2
    have hEnd : s.toNNReal ≤ endTime T σ ζ := live_endTime hT' ζ hz.2
    have hsm : s ∈ Ioc (0:ℝ) (endTime T σ ζ:ℝ) :=
      ⟨hz.1,Real.toNNReal_le_iff_le_coe.mp hEnd⟩
    obtain ⟨hd0,hi,hpow⟩ := hs hsm
    have hMeq : (LL (ζ,s)).toMeasure = M (ζ,s) := by
      change (Function.leftLim (fun t => Y t ζ) s.toNNReal).toMeasure = _
      simpa only [hYV,dualDensityMeasure,jointDualField,M] using hd0
    have hmfin : M (ζ,s) univ ≠ ∞ := by rw [← hMeq]; exact measure_ne_top _ _
    have hkfin : k (ζ,s) ≠ ∞ := by
      unfold k jointDualField
      rw [← ofReal_integral_eq_lintegral_ofReal hpow (ae_of_all _ fun x => Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
      exact ENNReal.ofReal_ne_top
    have hNeq : (N (ζ,s)).toMeasure = M (ζ,s) := by
      have hf : dualDensityMeasure v (ζ,s) univ ≠ ∞ := hmfin
      simp [N,dualDensityFinite,M,hf]
    exact ⟨hmfin,hkfin,fun i => by rw [hNeq,hMeq]⟩
  have ht := (Measure.ae_ae_comm (μ:=Q) (ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) hevent).mp hζ
  filter_upwards [ht,ae_restrict_mem measurableSet_Ioc] with s hs hst
  filter_upwards [hs,he] with ζ hz hYV
  intro hlive
  obtain ⟨hmfin,hkfin,htest⟩ := hz ⟨hst.1,hlive⟩
  have heq := hsep (LL (ζ,s)) (N (ζ,s)) htest
  have hN : (N (ζ,s)).toMeasure = M (ζ,s) := by
    have hf : dualDensityMeasure v (ζ,s) univ ≠ ∞ := hmfin
    simp [N,dualDensityFinite,M,hf]
  have hden : (Function.leftLim (fun t => V t ζ) s.toNNReal).toMeasure =
      volume.withDensity (fun x => ENNReal.ofReal (v s.toNNReal ζ x:ℝ)) := by
    have hh := congrArg FiniteMeasure.toMeasure heq
    rw [hN] at hh
    simpa only [LL,hYV,M,dualDensityMeasure,jointDualField] using hh
  have hgm : Measurable (fun x => (v s.toNNReal ζ x:ℝ)) := (physical_field_meas raw.predictable ζ).comp measurable_prodMk_left
  refine ⟨hden,density_integrable_real (fun _ => NNReal.coe_nonneg _) hgm hden,?_⟩
  exact (lintegral_ofReal_ne_top_iff_integrable (hgm.pow_const α).aestronglyMeasurable
    (ae_of_all _ fun x => Real.rpow_nonneg (NNReal.coe_nonneg _) _)).mp hkfin

end G04.Dual.Grid
#print axioms G04.Dual.Grid.jointDualField_meas
#print axioms G04.Dual.Grid.dualDensityMeasure_meas
#print axioms G04.Dual.Grid.dualDensityFinite_meas
#print axioms G04.Dual.Grid.raw_density_time_first
