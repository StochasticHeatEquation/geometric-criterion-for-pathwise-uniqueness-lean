import Unified.L15Boundary.TwoRestarts
import Unified.Local17.OrderedHeat
import Unified.Local18.FocusVariation
import Unified.HeatStart

/-! Build the time-zero probability from the actual exit measures.
The fourth moment condition is provided before normalization. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open Unified.Local17.Physical (variation variation_add_of_order)
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair

def normalizeExit (ν : State) : Measure ℝ :=
  (ν.toMeasure univ)⁻¹ • ν.toMeasure

def centered (x : ℝ) (ν : Measure ℝ) := ν.map (fun y => y-x)

def fourth (x : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((y-x)^4) ∂ν

theorem normalizeExit_meas : Measurable normalizeExit := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have mu : Measurable (fun ν : State => ν.toMeasure univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtypeVal
  have ms : Measurable (fun ν : State => ν.toMeasure S) :=
    (Measure.measurable_coe hS).comp measurable_subtypeVal
  simp only [normalizeExit,Measure.smul_apply,smul_eq_mul]
  exact mu.inv.mul ms

theorem normalized_exit {ν : State} {x B : ℝ} (hp : 0 < total ν)
    (bound : fourth x ν.toMeasure ≤ ν.toMeasure univ * ENNReal.ofReal B) :
    IsProbabilityMeasure (normalizeExit ν) ∧
    ν.toMeasure = ENNReal.ofReal (total ν) • normalizeExit ν ∧
    fourth 0 (centered x (normalizeExit ν)) ≤ ENNReal.ofReal B := by
  have nz : ν.toMeasure univ ≠ 0 := by
    intro e
    simp [total,measureReal_def,e] at hp
  have fin : ν.toMeasure univ ≠ ∞ := measure_ne_top _ _
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [normalizeExit,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel nz fin]
  · rw [total,measureReal_def,ENNReal.ofReal_toReal fin,normalizeExit,smul_smul,
      ENNReal.mul_inv_cancel nz fin,one_smul]
  · have mf : Measurable (fun y : ℝ => ENNReal.ofReal ((y-0)^4)) := by fun_prop
    have mt : Measurable (fun y : ℝ => y-x) := measurable_id.sub measurable_const
    rw [fourth,centered,lintegral_map mf mt,normalizeExit,lintegral_smul_measure]
    simp only [sub_zero,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left bound (show 0 ≤ (ν.toMeasure univ)⁻¹ from bot_le)).trans_eq
      (ENNReal.inv_mul_cancel_left nz fin)

theorem centered_heat (lo₀ : State) (x : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫ y, heatKernel (100*l) (0-y) ∂centered x lo₀.toMeasure) =
      HeatStart.evolve lo₀ (100*l) x := by
  have ht : 0 < 100*l := by positivity
  have m : Measurable (fun y : ℝ => y-x) := measurable_id.sub measurable_const
  have c : Continuous (fun y : ℝ => heatKernel (100*l) (0-y)) :=
    (continuous_heatKernel ht).comp (continuous_const.sub continuous_id)
  rw [centered,integral_map m.aemeasurable c.aestronglyMeasurable,HeatStart.evolve]
  simp only [zero_sub,neg_sub]

theorem variation_sum (lo₀ ν : State) : variation (lo₀+ν) lo₀ = ν := by
  have le : lo₀.toMeasure ≤ (lo₀+ν).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_iff.mpr (fun B _ => by rw [Measure.add_apply]; exact le_self_add)
  have eq := variation_add_of_order (μ := lo₀+ν) (ν := lo₀) le
  rw [FiniteMeasure.toMeasure_add,add_comm lo₀.toMeasure] at eq
  apply FiniteMeasure.toMeasure_injective
  simpa only [Measure.add_sub_cancel] using congrArg (· - lo₀.toMeasure) eq

def Profile (x k A h : ℝ) (ν lo₀ : State) : Prop :=
  fourth x ν.toMeasure ≤ ν.toMeasure univ * ENNReal.ofReal (A*h^2) ∧
  ∀ l : ℝ, h ≤ l → l ≤ 1 → HeatStart.evolve lo₀ (100*l) x ≤ A*l^k

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {N : Ω → E} {ρ : Measure E} {f : Reader E} {μ : State}

theorem backward_profile (swap : Swap P F p.t N p.cut n.cut θ η)
    (time : n.t = p.t) (centre : n.x = p.x)
    (front : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w)) :
    ∀ᵐ w ∂P.restrict n.cut, Profile n.x k A h ((δ ∘ η) w) (X n.t (η w)) := by
  rw [time,centre]
  exact swap.pull (p := fun w => Profile p.x k A h (δ w) (X p.t w)) front

/-- No extra radius is needed beyond one unit in physical coordinates. -/
theorem active_center {x R : ℝ} {D : Set ℝ} (hx : |x| ≤ 1)
    (room : Icc (-(R+1)) (R+1) ⊆ D) :
    Icc (-R) R ⊆ (fun y => x+y) ⁻¹' D := by
  intro y hy
  obtain ⟨a,b⟩ := abs_le.mp hx
  change x+y ∈ D
  apply room
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

end SHEUnified.PairFive.Restart
