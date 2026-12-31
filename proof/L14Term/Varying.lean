import L14Term.Amplitude
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
open SHEClosed.Conditional
namespace SHEUnified.L14Amplitude
variable {α γ x u v s t : ℝ}


variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
set_option maxHeartbeats 200000


theorem varying_bound {F B : ℕ → E → ℝ} {g : E → ℝ}
    (mf : ∀ n, Measurable (F n)) (mb : ∀ n, Measurable (B n)) (mg : Measurable g)
    (ib : ∀ n, Integrable (B n) μ) (ig : Integrable g μ)
    (ng : ∀ z, 0 ≤ g z) (bd : ∀ n z, 0 ≤ F n z ∧ F n z ≤ B n z)
    (lf : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 0))
    (lb : ∀ᵐ z ∂μ, Tendsto (fun n => B n z) atTop (𝓝 (g z)))
    (total : Tendsto (fun n => ∫ z, B n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ))) :
    Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 0) := by
  let f n z := min (F n z) (g z)
  let b n z := min (B n z) (g z)
  have af n : Measurable (f n) := (mf n).min mg
  have ab n : Measurable (b n) := (mb n).min mg
  have df (n : ℕ) (z : E) : ‖f n z‖ ≤ g z := by
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (bd n z).1 (ng z))]
    exact min_le_right _ _
  have db (n : ℕ) (z : E) : ‖b n z‖ ≤ g z := by
    unfold b
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min ((bd n z).1.trans (bd n z).2) (ng z))]
    exact min_le_right _ _
  have tf : Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (af n).aestronglyMeasurable) ig (fun n => .of_forall (df n)) ?_
    filter_upwards [lf] with z hz
    simpa only [min_eq_left (ng z)] using (hz.min (tendsto_const_nhds (x:=g z)))
  have tb : Tendsto (fun n => ∫ z, b n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (ab n).aestronglyMeasurable) ig (fun n => .of_forall (db n)) ?_
    filter_upwards [lb] with z hz
    simpa using (hz.min (tendsto_const_nhds (x:=g z)))
  have up := tf.add (total.sub tb)
  rw [integral_zero,sub_self,add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun n => integral_nonneg fun z => (bd n z).1) ?_
  intro n
  have gf := ig.mono' (af n).aestronglyMeasurable (.of_forall (df n))
  have gb := ig.mono' (ab n).aestronglyMeasurable (.of_forall (db n))
  have fi := (ib n).mono_nonneg (mf n).aestronglyMeasurable
    (.of_forall fun z => (bd n z).1) (.of_forall fun z => (bd n z).2)
  dsimp only
  have j : Integrable (fun z => B n z - b n z) μ := (ib n).sub gb
  rw [← integral_sub (ib n) gb,← integral_add gf j]
  apply integral_mono fi (gf.add j)
  intro z
  change F n z ≤ min (F n z) (g z) + (B n z - min (B n z) (g z))
  have h := (bd n z).2
  grind

end SHEUnified.L14Amplitude
end
#print axioms SHEUnified.L14Amplitude.varying_bound
