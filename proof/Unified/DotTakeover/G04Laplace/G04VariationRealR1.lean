import Unified.DotTakeover.G04Laplace.G04FinalProductR1
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Grid
open Smooth
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {ν₀ : FiniteMeasure ℝ} {r a : ℝ≥0} {α γ : ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

/-- Genuine random total variation norm is a.e. measurable on the
original forward law, including r=0; no change of probability space. -/
theorem shifted_TV_aemeas (path : Paths.PathData P F α ν₀ X u) (ha : 0 < a) :
    AEMeasurable (fun ω => SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a) P := by
  have hta : 0 < r+a := by positivity
  obtain ⟨w,hw,hcont,hd⟩ := G17Closed.Joint.continuous_slice path ((r+a:ℝ≥0):ℝ) (NNReal.coe_pos.mpr hta)
  have hX := (path.adapted r).mono (F.le _) le_rfl
  let g (z : Ω × ℝ) := ‖(w z.1 z.2:ℝ)-HeatStart.evolve (X r z.1) a z.2‖ₑ
  have hU : Measurable (fun z : Ω × ℝ => (w z.1 z.2:ℝ)) := measurable_coe_nnreal_real.comp hw
  have hH : Measurable (fun z : Ω × ℝ => HeatStart.evolve (X r z.1) a z.2) :=
    Absorption.joint_heat.comp ((hX.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have hg : Measurable g := (hU.sub hH).eNorm
  have hEq : (fun ω => SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a) =ᵐ[P]
      fun ω => ∫⁻ x, g (ω,x) := by
    filter_upwards [hd] with ω hω
    have hden : (X (r+a) ω).toMeasure = Paths.densityMeasure (w ω) :=
      by simpa only [Real.toNNReal_coe] using hω
    have hgm : Measurable (fun x => (w ω x:ℝ)) := measurable_coe_nnreal_real.comp (hw.comp measurable_prodMk_left)
    have hi := density_integrable_real (fun x => NNReal.coe_nonneg (w ω x)) hgm (hden.trans (density_ofReal_eq _))
    exact SHEClosed.Actual.variation_eq (X r ω) (X (r+a) ω) (hw.comp measurable_prodMk_left) hi hden (NNReal.coe_pos.mpr ha)
  exact (hg.lintegral_prod_right' (ν:=(volume:Measure ℝ))).aemeasurable.congr hEq.symm

theorem stable_shifted_TV_real {aIdx : Stable.Index} {N : Stable.MarkedPRM aIdx P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (ha : 0 < a) :
    (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal =
      ∫ ω, (SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a).toReal ∂P := by
  have hm := shifted_TV_aemeas (r:=r) (stable_actual_pathData hx) ha
  have hn := SHEClosed.Actual.stable_shifted_variation_finite hx r ha
  exact (integral_toReal hm (ae_lt_top' hm hn)).symm

theorem gaussian_shifted_TV_real {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (ha : 0 < a) :
    (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal =
      ∫ ω, (SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a).toReal ∂P := by
  have hm := shifted_TV_aemeas (r:=r) (gaussian_actual_pathData hx) ha
  have hn := SHEClosed.Actual.gaussian_shifted_variation_finite hx r ha
  exact (integral_toReal hm (ae_lt_top' hm hn)).symm
end G04.Dual.Grid
#print axioms G04.Dual.Grid.shifted_TV_aemeas
#print axioms G04.Dual.Grid.stable_shifted_TV_real
#print axioms G04.Dual.Grid.gaussian_shifted_TV_real
