import L14Term.Value
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem Unified
open scoped NNReal ENNReal
open SHEClosed.Conditional
namespace SHEUnified.L14Amplitude
variable {α γ x u v s t : ℝ}


variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
set_option maxHeartbeats 200000


/-- The space E can be a whole finite spacetime slab. There is no
assumed integrable dominating envelope across all stages. -/
def Energy (μ : Measure E) (w : ℕ → E → ℝ≥0) (W : E → ℝ≥0) :=
  (∀ n, Measurable (w n)) ∧ Measurable W ∧
  (∀ n, Integrable (fun z => mass (w n z)) μ) ∧
  Integrable (fun z => mass (W z)) μ ∧
  (∀ᵐ z ∂μ, Tendsto (fun n => (w n z:ℝ)) atTop (𝓝 (W z:ℝ))) ∧
  Tendsto (fun n => ∫ z, mass (w n z) ∂μ) atTop (𝓝 (∫ z, mass (W z) ∂μ))

theorem Energy.err {w : ℕ → E → ℝ≥0} {W : E → ℝ≥0} (hw : Energy μ w W)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) {y : E → ℝ} (my : Measurable y)
    (n : ℕ) : Integrable (fun z =>
      |value α γ n (y z) (w n z) - (W z:ℝ)^(α*γ)|) μ := by
  obtain ⟨mw,mW,iw,iW,_⟩ := hw
  have mR : Measurable (fun z => (W z:ℝ)^(α*γ)) := by fun_prop
  apply ((iw n).add iW).mono_nonneg
    (continuous_abs.measurable.comp ((value_meas α γ n my (mw n)).sub mR)).aestronglyMeasurable
    (ae_of_all _ fun _ => abs_nonneg _)
  filter_upwards with z
  obtain ⟨lo,hi⟩ := value_bounds ha hg n (y z) (w n z)
  change |value α γ n (y z) (w n z) - (W z:ℝ)^(α*γ)| ≤ mass (w n z) + mass (W z)
  refine (abs_sub (value α γ n (y z) (w n z)) ((W z:ℝ)^(α*γ))).trans ?_
  rw [abs_of_nonneg lo,abs_of_nonneg (Real.rpow_nonneg
    (show 0 ≤ (W z:ℝ) from (W z).val_nonneg) (α*γ))]
  exact add_le_add hi (power_major ha hg _)

theorem gap_L1 {w l : ℕ → E → ℝ≥0} {W L : E → ℝ≥0}
    (hw : Energy μ w W) (hl : Energy μ l L)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) {y : E → ℝ} (my : Measurable y) :
    Tendsto (fun n => ∫ z, |gapPower α γ n (y z) (w n z) (l n z) -
      ((W z:ℝ)^(α*γ) - (L z:ℝ)^(α*γ))| ∂μ) atTop (𝓝 0) := by
  have err := fun n => (hw.err ha hg my n).add (hl.err ha hg my n)
  obtain ⟨mw,mW,iw,iW,aw,tw⟩ := hw
  obtain ⟨ml,mL,il,iL,al,tl⟩ := hl
  have h := (value_L1 ha hg my mw mW iw iW aw tw).add (value_L1 ha hg my ml mL il iL al tl)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  let F := fun z => |value α γ n (y z) (w n z) - (W z:ℝ)^(α*γ)|
  let G := fun z => |value α γ n (y z) (l n z) - (L z:ℝ)^(α*γ)|
  have i : Integrable F μ := (show Energy μ w W from ⟨mw,mW,iw,iW,aw,tw⟩).err ha hg my n
  have j : Integrable G μ := (show Energy μ l L from ⟨ml,mL,il,iL,al,tl⟩).err ha hg my n
  change _ ≤ (∫ z, F z ∂μ) + ∫ z, G z ∂μ
  rw [← integral_add i j]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (err n)
  filter_upwards with z
  unfold gapPower
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

end SHEUnified.L14Amplitude
end
#print axioms SHEUnified.L14Amplitude.gap_L1
