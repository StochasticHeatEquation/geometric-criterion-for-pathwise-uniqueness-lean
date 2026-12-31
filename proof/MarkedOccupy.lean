import JumpContinuity

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Theory13.DC30
variable {L : Model (sites n)} {b : State (sites n)}
    {Z : Ω → Unified.Theory11.Path (sites n)}

theorem marked_joint_meas {a : State I}
    (hx : Forever M N (fun _ => 0) (fun _ => a) X) :
    Measurable (fun z : ℝ≥0 × Ω => X z.2 z.1) := by
  apply Measurable.of_eval
  intro i
  apply Unified.BridgeLimit.joint_of_right (I := fun t ω => X ω t i)
  · intro t
    exact (measurable_pi_apply i).comp (((hx t).adapted t).mono (F.le t) le_rfl)
  · intro ω t
    exact (continuous_apply i).continuousAt.comp_continuousWithinAt
      (((hx t).paths ω).isRightContinuous t)

theorem cell_mass_read (l : ℝ) (v : State (sites n)) :
    Theory13.mass (sites n) l (zeroOutside (sites n) v) = l * ∑ i, v i := by
  rw [Theory13.mass,← Finset.sum_attach]
  simp [zeroOutside]

theorem marked_cell_data (hb : 0 ≤ b)
    (h : Forever L N (fun _ => 0) (fun _ => b) Z) (v : ℝ) :
    let X := cells (fun t ω => Z ω t)
    Law P (sites n) v X ∧ Occupied P (sites n) v X ∧
      (∀ ω, X 0 ω = zeroOutside (sites n) b) ∧
      ∀ t : ℝ, Integrable (fun ω => Theory13.mass (sites n) L.l (X t ω)) P ∧
        (∫ ω, Theory13.mass (sites n) L.l (X t ω) ∂P) ≤ L.l * ∑ i, b i := by
  intro X
  have ht' : Continuous Real.toNNReal := by fun_prop
  have hj : Measurable (Function.uncurry X) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ sites n
    · simp only [X,Function.uncurry,cells,zeroOutside,dite_eq_left hi]
      exact (measurable_pi_apply (⟨i,hi⟩ : sites n)).comp
        ((marked_joint_meas h).comp (measurable_fst.real_toNNReal.prodMk measurable_snd))
    · simp [X,Function.uncurry,cells,zeroOutside,hi]
  have hl : Law P (sites n) v X := by
    refine ⟨fun t _ => hj.comp (measurable_const.prodMk measurable_id),?_,?_⟩
    · intro t _
      filter_upwards [forever_order (isStoppingTime_const F 0) h h] with ω hw i hi
      simpa [X,cells,zeroOutside,hi] using ((hw le_rfl t.toNNReal bot_le).2 hb) ⟨i,hi⟩
    · intro t _
      filter_upwards [marked_continuous_at h t.toNNReal] with ω hw
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_pi.mpr
      intro i
      by_cases hi : i ∈ sites n
      · simp only [X,cells,zeroOutside,dite_eq_left hi]
        exact (continuous_apply (⟨i,hi⟩ : sites n)).continuousAt.comp
          (hw.comp ht'.continuousAt)
      · simp [X,cells,zeroOutside,hi,continuousAt_const]
  have hu (t : ℝ) : Integrable (fun ω => Theory13.mass (sites n) L.l (X t ω)) P ∧
      (∫ ω, Theory13.mass (sites n) L.l (X t ω) ∂P) ≤ L.l * ∑ i, b i := by
    simp only [X,cells,cell_mass_read,integral_const_mul]
    have hmean := marked_total_bound hb h t.toNNReal
    exact ⟨hmean.1.const_mul _,mul_le_mul_of_nonneg_left hmean.2 L.hl.le⟩
  refine ⟨hl,occupied_of_mass L.hl hl hj (fun s _ => hu s),?_,hu⟩
  intro ω
  simpa only [X,cells,Real.toNNReal_zero] using
    congrArg (zeroOutside (sites n)) ((h 0).start ω)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.marked_joint_meas
#print axioms Unified.Theory12.DC30.marked_joint_meas
#check Unified.Theory12.DC30.cell_mass_read
#print axioms Unified.Theory12.DC30.cell_mass_read
#check Unified.Theory12.DC30.marked_cell_data
#print axioms Unified.Theory12.DC30.marked_cell_data
