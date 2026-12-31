import K3StablePole
import Unified.Local17.JumpRoot
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Group13.Absorbing SHEClosed.Actual White
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {g : Ω → ℝ → ℝ}

open Unified.Shift
abbrev shiftedD (D : MarkedPRM a P F) (b : ℝ≥0) :=
  randomPRM D (τ:=fun _ => b) (isStoppingTime_const F b)

theorem shift_mark (b T : ℝ≥0) (γ x : ℝ) (u : Paths.Field Ω) :
    (futureSet 0 univ).indicator (shifted (fun _ => b)
      (timeMarkField γ u (terminal (b+T) x))) =
    markedSlice (fun w s y => pole T x γ (after b u) s w y) 0 T univ := by
  funext z
  by_cases h : 0 < z.2.1
  · have hb : 0 < b + z.2.1 := add_pos_of_nonneg_of_pos b.2 h
    simp [futureSet,indicator,shifted,translate,timeMarkField,terminal,Mild.onTime,MildKernel.φ,
      markedSlice,pole,White.after,h,hb]
  simp [futureSet,indicator,h,markedSlice]

theorem original_pole (sol : LocalSolution D γ μ X u)
    (b T : ℝ≥0) (ht : 0 < T) (x : ℝ) (basis : HilbertBasis ι ℝ ℝ)
    (hg : ∀ᵐ ω ∂P, Integrable (g ω) ∧ 0 ≤ᵐ[volume] g ω ∧
      (X b ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g ω y)))
    {M : ℝ≥0 → Ω → ℝ}
    (j : Tail.Jump basis (shiftedD D b) (pole T x γ (after b u)) 0 T univ M) :
    ∀ᵐ ω ∂P, (profile X (show 0 < b+T from add_pos_of_nonneg_of_pos b.2 ht) x ω : ℝ) =
      AbsorptionSign.K (T:ℝ) (g ω) x + M T ω := by
  have hpos : 0 < b+T := add_pos_of_nonneg_of_pos b.2 ht
  have hr : (b:ℝ) < ((b+T:ℝ≥0):ℝ) := by
    rw [NNReal.coe_add]
    exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht)
  obtain ⟨I,hi,he⟩ := ((stable_terminal sol.weakSolution hpos).2 x).2
  obtain ⟨J,hj,hb⟩ := sol.smoothed b hr x
  have pre : J b =ᵐ[P] I b := by
    apply Local17.Poles.jump_restrict (γ:=γ) (u:=u) (ε:=0) (x:=x)
      (show b ≤ b+T from le_self_add) (N:=D)
    · simpa only [add_zero,terminal] using hi
    simpa only [add_zero] using hj
  have hs := (jump_shift (τ:=fun _ => b) (isStoppingTime_const F b) hi).after 0
  rw [shift_mark] at hs
  have hu : Paths.PredictableField (later F b).predictable (after b u) :=
    Unified.Shift.field (τ:=fun _ => b) (isStoppingTime_const F b) sol.paths.predictable
  have hjump := j.scalarize (pole_pred hu T x γ) MeasurableSet.univ (pole_clock sol b T ht x) (1:ℝ)
  simp only [Real.inner_apply,one_mul] at hjump
  filter_upwards [he,hb,pre,hjump.unique hs,hg] with w h1 h2 h3 h4 h5
  have eq : ((b+T:ℝ≥0):ℝ) - b = (T:ℝ) := by rw [NNReal.coe_add,add_sub_cancel_left]
  rw [h3,eq,start_heat _ h5.1 h5.2.1 h5.2.2] at h2
  have h6 := h4 T
  simp only [min_eq_left (show (0:ℝ≥0) ≤ T from bot_le),add_zero,sub_self,sub_zero] at h6
  rw [h1,h2,h6]
  ring

#print axioms original_pole
end SHEUnified.K3.Cut