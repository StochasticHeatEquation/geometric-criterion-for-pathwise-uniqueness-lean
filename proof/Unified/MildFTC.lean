import Unified.MildBasic
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
variable {φ ψ : Family} {C : ℝ} {J : Test → Ω → ℝ} {a b c : ℝ≥0}

theorem section_cont {f : Family} (hc : ContinuousOn (Function.uncurry f) (strip T))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) : Continuous (f s) :=
  hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _x => ⟨hs,mem_univ _⟩)

theorem time_mem (ha : a ≤ T) : (a : ℝ) ∈ Icc (0:ℝ) (T:ℝ) := ⟨a.val_nonneg,ha⟩

theorem Regular.ftc (h : Regular T φ ψ C) (μ : FiniteMeasure ℝ) (hab : a ≤ b) (hb : b ≤ T) :
    IntegrableOn (fun s => pair μ (ψ s)) (Ioc (a:ℝ) b) volume ∧
    (∫ s in Ioc (a:ℝ) b, pair μ (ψ s)) = pair μ (φ b) - pair μ (φ a) := by
  have hs : Icc (a:ℝ) (b:ℝ) ⊆ Icc (0:ℝ) T := Icc_subset_Icc a.val_nonneg hb
  have hi : Integrable (Function.uncurry ψ)
      ((volume.restrict (Ioc (a:ℝ) b)).prod (μ : Measure ℝ)) := by
    have hm : MeasurableSet (Ioc (a:ℝ) (b:ℝ) ×ˢ (univ : Set ℝ)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hsub : Ioc (a:ℝ) (b:ℝ) ×ˢ (univ : Set ℝ) ⊆ strip T :=
      prod_mono (Ioc_subset_Icc_self.trans hs) Subset.rfl
    rw [← Measure.restrict_univ (μ := (μ : Measure ℝ)), Measure.prod_restrict]
    refine IntegrableOn.of_bound ?_ ((h.dt.mono hsub).aestronglyMeasurable hm) C ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top (measure_lt_top ..)
    filter_upwards [ae_restrict_mem hm] with p hp
    exact (h.bound _ (hsub hp).1 p.2).2.1
  have hf (s) (ht : s ∈ Icc (0:ℝ) (T:ℝ)) : Integrable (φ s) (μ : Measure ℝ) :=
    (integrable_const C).mono' (h.test s ht).1.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (h.bound s ht x).1)
  refine ⟨hi.integral_prod_left,?_⟩
  unfold pair
  rw [integral_integral_swap hi,← integral_sub (hf _ (time_mem hb)) (hf _ (time_mem (hab.trans hb)))]
  apply integral_congr_ae
  filter_upwards with x
  have hh : ContinuousOn (fun s => ψ s x) (Icc (a:ℝ) b) :=
    h.dt.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h' => ⟨hs h',mem_univ _⟩)
  have ha : (a : ℝ) ≤ b := hab
  rw [← intervalIntegral.integral_of_le ha]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φ s x)
  · rw [uIcc_of_le ha]
    exact fun s ht => h.time s (hs ht) x
  · exact hh.intervalIntegrable_of_Icc ha

end Unified.Mild
