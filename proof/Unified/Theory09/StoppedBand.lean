import Unified.Theory09.DriftProduct

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}


abbrev heatWindow (s : ℝ≥0) := (volume : Measure ℝ).restrict (Ioc 0 (s:ℝ))

def halfDrift (X : Paths.Process Ω) (f : ℝ → ℝ) (ω : Ω) (s : ℝ) :=
  (1/2:ℝ) * Gaussian.drift X f ω s

def bandRead (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (n : ℕ) (ω : Ω) :=
  mixedPast (heatWindow (θ ω)) a (D.N ω) (Gaussian.pair μ f) (halfDrift X f ω)
    (fun p => bandTest a θ γ u f n (ω,p))

theorem prefix_heat_window (s t : ℝ≥0) (b : ℝ → ℝ) :
    prefixHeat (heatWindow s) b t = ∫ r in Ioc (0:ℝ) ((min s t : ℝ≥0):ℝ), b r := by
  rw [prefixHeat,heatWindow,Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext r
  simp only [mem_inter_iff,mem_Iic,mem_Ioc,NNReal.coe_min,le_min_iff]
  tauto

theorem prefix_heat_cont (s : ℝ≥0) {b : ℝ → ℝ} (hb : Integrable b (heatWindow s)) :
    Continuous (fun t : ℝ≥0 => prefixHeat (heatWindow s) b t) := by
  simp_rw [prefix_heat_window]
  have hi : IntegrableOn b (Icc (0:ℝ) (s:ℝ)) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hb
  exact (intervalIntegral.continuousOn_primitive hi).comp_continuous
    (NNReal.continuous_coe.comp (continuous_const.min continuous_id))
    (fun t => ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (min_le_left ..)⟩)

theorem bandRead_left (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (hf : Gaussian.IsTest f) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun s => bandProjection D μ X θ γ u f n s ω)
      (𝓝[<] t) (𝓝 (bandRead D μ X θ γ u f n ω t)) := by
  obtain ⟨_,_,_,he⟩ := S.equation _ hf
  filter_upwards [he,band_sections D (bandTest_simple S hθ hf n)] with ω hw hu t
  have hb : Integrable (halfDrift X f ω) (heatWindow (θ ω)) :=
    (hw (θ ω)).2.2.1.integrable.const_mul _
  have hc := (prefix_heat_cont _ hb).continuousWithinAt (x := t) (s := Iio t)
  refine ((tendsto_const_nhds (x := Gaussian.pair μ f) |>.add hc.tendsto).add
    (rawPast_limit hu.1 hu.2 t)).congr' (.of_forall fun s => ?_)
  unfold halfDrift
  rw [prefix_heat_window,integral_const_mul]
  rfl

theorem bandRead_terminal (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (ht : ∀ ω, θ ω ≤ T) (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (n : ℕ) (ω : Ω) :
    bandProjection D μ X θ γ u f n T ω =
      Gaussian.pair μ f + (∫ s, halfDrift X f ω s ∂heatWindow (θ ω)) +
        compensatedTotal a (D.N ω) (fun p => bandTest a θ γ u f n (ω,p)) := by
  have hu : cutOffAt T (bandTest a θ γ u f n) := closedBand_cut ht _ _ _
  unfold halfDrift
  rw [total_eq_value_aux a _ hu ω,integral_const_mul,
    bandProjection,projectionBase,min_eq_left (ht ω)]
  rfl

theorem stopped_projection_product (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) (n : ℕ) :
    let U := bandTest a θ γ u f n
    let V := bandTest a θ γ u g n
    let Y := bandRead D μ X θ γ u f n
    let Z := bandRead D μ X θ γ u g n
    ∀ᵐ ω ∂P,
      bandProjection D μ X θ γ u f n T ω * bandProjection D μ X θ γ u g n T ω -
        Gaussian.pair μ f * Gaussian.pair μ g =
        heatTerm (heatWindow (θ ω)) (Y ω) (halfDrift X g ω) +
        heatTerm (heatWindow (θ ω)) (Z ω) (halfDrift X f ω) +
        markTerm a (D.N ω) (Y ω) (fun p => V (ω,p)) +
        markTerm a (D.N ω) (Z ω) (fun p => U (ω,p)) +
        D.value (fun p => U p * V p) T ω + bandDrift a U V ω := by
  intro U V Y Z
  have hu := bandTest_simple S hθ hf n
  have hv := bandTest_simple S hθ hg n
  have hcut : cutOffAt T U := closedBand_cut ht _ _ _
  have hp : cutOffAt T (fun p => U p * V p) := by
    intro ω p h
    simp only [hcut ω p h,zero_mul]
  obtain ⟨_,_,_,he⟩ := S.equation _ hf
  obtain ⟨_,_,_,he'⟩ := S.equation _ hg
  filter_upwards [he,he',D.sigmaFinite_ae,sample_simple D,band_sections D hu,
    band_sections D hv,band_sections D (band_mul hu hv)] with ω hx hy hN hs h₁ h₂ h₃
  have : SigmaFinite (D.N ω) := hN
  have hW : ∀ᵐ s ∂heatWindow (θ ω), 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  have hb : Integrable (halfDrift X f ω) (heatWindow (θ ω)) :=
    (hx (θ ω)).2.2.1.integrable.const_mul _
  have hd : Integrable (halfDrift X g ω) (heatWindow (θ ω)) :=
    (hy (θ ω)).2.2.1.integrable.const_mul _
  have hm := mixed_product (Gaussian.pair μ f) (Gaussian.pair μ g) hW hs hb hd
    h₁.1 h₁.2 h₂.1 h₂.2 h₃.1
  dsimp only at hm
  rw [total_eq_value_aux a _ hp ω] at hm
  rw [bandRead_terminal D μ X ht,bandRead_terminal D μ X ht]
  exact hm

end Unified.Theory09
