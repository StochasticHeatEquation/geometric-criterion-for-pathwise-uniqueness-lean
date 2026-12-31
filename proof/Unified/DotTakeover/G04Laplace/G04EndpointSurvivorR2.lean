import Unified.DotTakeover.G04Laplace.G04FixedCompareActualR1
import Unified.DotTakeover.G04Laplace.G04ZeroWeightActualR2
import Unified.DotTakeover.G04Laplace.G04DualCompareBoundV2
import Actual.Variation
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {v : Paths.Field E} {η σ : E → WithTop ℝ≥0} {R T r a : ℝ≥0}
    {B : Set Ω} {α γ ε L C : ℝ} {b : Branch} {J : E → List Hit}
    {μ : FiniteMeasure ℝ} {ν₀ : FiniteMeasure ℝ}

theorem raw_alive_measure_le {f : ℝ → ℝ} (ho : Outcome Q G f μ V v η J α γ b ε L C T) :
    CompareBound.aliveMeasure Q V (first η T α v C) T ≤ heat μ T := by
  let σ := first η T α v C
  have hs := CompareBound.alive_measurableSet ho.stop (T:=T)
  have hm := CompareBound.terminal_measurable ho.raw.adapted (T:=T)
  apply Measure.le_iff.mpr
  intro A hA
  obtain ⟨hi,hle⟩ := ho.alive A hA
  have hn (ζ : E) : 0 ≤ survive V σ T A ζ := by
    unfold survive
    exact indicator_nonneg (fun _ _ => measureReal_nonneg) _
  have he : (CompareBound.aliveSet σ T).indicator (fun ζ => (V T ζ).toMeasure A) =
      fun ζ => ENNReal.ofReal (survive V σ T A ζ) := by
    funext ζ
    by_cases hζ : ζ ∈ CompareBound.aliveSet σ T
    · have hζ' : ζ ∈ {ζ | (T:WithTop ℝ≥0) < σ ζ} := hζ
      rw [indicator_of_mem hζ,survive,indicator_of_mem hζ',Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hζ' : ζ ∉ {ζ | (T:WithTop ℝ≥0) < σ ζ} := hζ
      rw [indicator_of_notMem hζ,survive,indicator_of_notMem hζ',ENNReal.ofReal_zero]
  change CompareBound.aliveMeasure Q V σ T A ≤ _
  rw [CompareBound.aliveMeasure,Measure.bind_apply hA hm.aemeasurable,← lintegral_indicator hs,he,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le

theorem raw_alive_lintegral_bound {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (ho : Outcome Q G f μ V v η J α γ b ε L C T)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ζ in aliveEvent (first η T α v C) T, ∫⁻ x, g x ∂(V T ζ).toMeasure ∂Q) ≤
      ENNReal.ofReal ‖f‖ * ∫⁻ x, g x := by
  have hm := CompareBound.terminal_measurable ho.raw.adapted (T:=T)
  change (∫⁻ ζ, ∫⁻ x, g x ∂(V T ζ).toMeasure ∂Q.restrict (CompareBound.aliveSet (first η T α v C) T)) ≤ _
  rw [← Measure.lintegral_bind hm.aemeasurable hg.aemeasurable]
  have h0 := raw_alive_measure_le ho
  rw [heat_eq hf hs hμ T] at h0
  exact (lintegral_mono' (h0.trans (CompareBound.heat_density_le f T)) le_rfl).trans_eq
    (by rw [lintegral_smul_measure,smul_eq_mul])

theorem heat_TV_contraction (path : Paths.PathData P F α ν₀ X u) (ha : 0 < a) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal |HeatStart.evolve (X (r+a) ω) h x -
      HeatStart.evolve (X r ω) (h+(a:ℝ)) x|) ≤ SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a := by
  have hta : 0 < r+a := by positivity
  obtain ⟨w,hw,hcont,hd⟩ := G17Closed.Joint.continuous_slice path ((r+a:ℝ≥0):ℝ) (NNReal.coe_pos.mpr hta)
  filter_upwards [hd] with ω hω
  have hden : (X (r+a) ω).toMeasure = Paths.densityMeasure (w ω) := by simpa only [Real.toNNReal_coe] using hω
  let g (x : ℝ) := (w ω x:ℝ)
  let f := HeatStart.evolve (X r ω) (a:ℝ)
  have hgn (x : ℝ) : 0 ≤ g x := NNReal.coe_nonneg _
  have hgm : Measurable g := measurable_coe_nnreal_real.comp (hw.comp measurable_prodMk_left)
  have hden' := hden.trans (density_ofReal_eq _)
  have hgi := density_integrable_real hgn hgm hden'
  have ha' : 0 < (a:ℝ) := NNReal.coe_pos.mpr ha
  have hfi := HeatStart.integrable (X r ω) ha'
  have hfm := (Mild.evolve_bounded (X r ω) ha').1.measurable
  have hfn (x : ℝ) : 0 ≤ f x := HeatStart.nonneg _ _ _
  let ρ := densityState f hfi hfn
  have hheat (x : ℝ) : HeatStart.evolve ρ h x = HeatStart.evolve (X r ω) (h+(a:ℝ)) x := by
    rw [evolve_density_eq (μ:=ρ) (g:=f) rfl hfn hfm]
    exact HeatStart.semigroup (X r ω) hh ha' x
  have hc := evolve_L1_diff_le hden' (ν:=ρ) (g:=f) rfl hgi hfi hgm hfm hgn hfn hh
  simp_rw [hheat] at hc
  have hi : Integrable (fun x => |HeatStart.evolve (X (r+a) ω) h x-HeatStart.evolve (X r ω) (h+(a:ℝ)) x|) :=
    ((HeatStart.integrable _ hh).sub (HeatStart.integrable _ (by positivity))).abs
  have heq := SHEClosed.Actual.variation_eq (X r ω) (X (r+a) ω) (hw.comp measurable_prodMk_left) hgi hden ha'
  rw [heq,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)]
  have heq' : (∫⁻ x, ‖(w ω x:ℝ)-HeatStart.evolve (X r ω) a x‖ₑ) = ENNReal.ofReal (∫ x, |g x-f x|) := by
    have hi' : Integrable (fun x => |g x-f x|) := (hgi.sub hfi).abs
    rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => abs_nonneg _)]
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal_abs]
  change ENNReal.ofReal (∫ x, |HeatStart.evolve (X (r+a) ω) h x-HeatStart.evolve (X r ω) (h+(a:ℝ)) x|) ≤
    ∫⁻ x, ‖(w ω x:ℝ)-HeatStart.evolve (X r ω) a x‖ₑ
  rw [heq']
  exact ENNReal.ofReal_le_ofReal hc

end G04.Dual.Grid
#print axioms G04.Dual.Grid.raw_alive_measure_le
#print axioms G04.Dual.Grid.raw_alive_lintegral_bound
#print axioms G04.Dual.Grid.heat_TV_contraction
