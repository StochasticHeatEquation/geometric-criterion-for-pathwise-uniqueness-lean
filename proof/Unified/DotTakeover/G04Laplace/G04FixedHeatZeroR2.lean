import Unified.DotTakeover.G04Laplace.G04HeatL1ZeroR4
import Unified.DotTakeover.G04Laplace.G04ReflectedMomentR2
import Unified.Local17.PinJointCentered
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth Weights

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {μ : FiniteMeasure ℝ} {R T : ℝ≥0}

/-- Original predictable density identifies the actual current measure
at a.e. positive deterministic time, not merely a left limit. -/
theorem current_density_time_first (path : Paths.PathData P F α μ X u) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ ω ∂P,
      (X s.toNNReal ω).toMeasure = Paths.densityMeasure (u s.toNNReal ω) := by
  have h := (G17Closed.Joint.left_iff_current (fun t => (path.adapted t).mono (F.le _) le_rfl)
    path.cadlag).mp path.leftDensity
  rw [← Measure.prod_swap] at h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h)

theorem density_ofReal_eq (f : ℝ → ℝ≥0) :
    Paths.densityMeasure f = volume.withDensity (fun x => ENNReal.ofReal (f x:ℝ)) := by
  simp only [Paths.densityMeasure,ENNReal.ofReal_coe_nnreal]

theorem density_integrable_real {ν : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hm : Measurable g)
    (hν : ν.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    Integrable g := by
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ hg)).mp
  have he := congrArg (fun M : Measure ℝ => M univ) hν
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  rw [← he]
  exact measure_ne_top _ _

theorem fixed_heat_zeroLag (path : Paths.PathData P F α μ X u) (s : ℝ) (hs : 0 < s)
    (hd : ∀ᵐ ω ∂P, (X s.toNNReal ω).toMeasure = Paths.densityMeasure (u s.toNNReal ω)) :
    ∀ᵐ x ∂volume, ∀ᵐ ω ∂P, Tendsto (fun n => HeatStart.evolve (X s.toNNReal ω) (zeroLag n) x) atTop
      (𝓝 (u s.toNNReal ω x:ℝ)) := by
  obtain ⟨w,hw,hcont,hwden⟩ := G17Closed.Joint.continuous_slice path s hs
  have hu : Measurable (fun z : Ω × ℝ => u s.toNNReal z.1 z.2) := by
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
      path.predictable.mono (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
    exact hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have heq : ∀ᵐ x ∂volume, ∀ᵐ ω ∂P, u s.toNNReal ω x = w ω x := by
    rw [← Measure.ae_ae_comm (p:=fun ω x => u s.toNNReal ω x = w ω x) (measurableSet_eq_fun hu hw)]
    filter_upwards [hd,hwden] with ω hdω hwω
    have h := (withDensity_eq_iff_of_sigmaFinite
      ((hu.comp measurable_prodMk_left).coe_nnreal_ennreal.aemeasurable)
      ((hw.comp measurable_prodMk_left).coe_nnreal_ennreal.aemeasurable)).mp (hdω.symm.trans hwω)
    exact h.mono fun x hx => ENNReal.coe_injective hx
  filter_upwards [heq] with x hx
  filter_upwards [hx,hwden] with ω he hden
  have hmeas : Measurable (fun x => (w ω x:ℝ)) := measurable_coe_nnreal_real.comp (hw.comp measurable_prodMk_left)
  have hden' : (X s.toNNReal ω).toMeasure = volume.withDensity (fun x => ENNReal.ofReal (w ω x:ℝ)) :=
    hden.trans (density_ofReal_eq _)
  have hi := density_integrable_real (fun x => NNReal.coe_nonneg _) hmeas hden'
  have hcont' : Continuous (fun x => (w ω x:ℝ)) := NNReal.continuous_coe.comp (hcont ω)
  rw [he]
  exact evolve_density_zeroLag hden' (fun x => NNReal.coe_nonneg _) hmeas hi hcont'.continuousAt

theorem reflected_current_density (path : Paths.PathData P F α μ X u) (hTR : T < R) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      (X ((R:ℝ)-s).toNNReal ω).toMeasure = Paths.densityMeasure (u ((R:ℝ)-s).toNNReal ω) := by
  have hm : MapsTo (fun s : ℝ => (R:ℝ)-s) (Ioc (0:ℝ) (T:ℝ)) (Ioi 0) := by
    intro s hs
    exact sub_pos.mpr (hs.2.trans_lt (NNReal.coe_lt_coe.mpr hTR))
  exact (((volume : Measure ℝ).measurePreserving_sub_left (R:ℝ)).quasiMeasurePreserving.restrict hm).ae
    (current_density_time_first path)

theorem reflected_heat_zeroLag (path : Paths.PathData P F α μ X u) (hTR : T < R) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
      Tendsto (fun n => HeatStart.evolve (X ((R:ℝ)-s).toNNReal ω) (zeroLag n) x) atTop
        (𝓝 (u ((R:ℝ)-s).toNNReal ω x:ℝ)) := by
  filter_upwards [reflected_current_density path hTR,ae_restrict_mem measurableSet_Ioc] with s hd hs
  exact fixed_heat_zeroLag path ((R:ℝ)-s) (sub_pos.mpr (hs.2.trans_lt (NNReal.coe_lt_coe.mpr hTR))) hd

end G04.Dual.Grid
#print axioms G04.Dual.Grid.current_density_time_first
#print axioms G04.Dual.Grid.density_integrable_real
#print axioms G04.Dual.Grid.fixed_heat_zeroLag
#print axioms G04.Dual.Grid.reflected_current_density
#print axioms G04.Dual.Grid.reflected_heat_zeroLag
