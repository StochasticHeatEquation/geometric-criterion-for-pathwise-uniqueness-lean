import K3BackwardTail
open CriticalGeometry

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ι : Type*} [Countable ι]


theorem at_origin (ν : FiniteMeasure ℝ) (s : ℝ) :
    HeatStart.evolve ν s 0 = heatMoment ν s := by
  simp [HeatStart.evolve,heatMoment,heatKernel_neg]
theorem smoothed_white (sol : Gaussian.Solution W γ μ X u)
    (b T : ℝ≥0) (ht : 0 < T) (s : ℝ≥0) (hs : s < T) (basis : HilbertBasis ι ℝ ℝ)
    {M : ℝ≥0 → Ω → ℝ}
    {ph : Tail.Pred (later F b) (pole T 0 γ (after b u))}
    {h : ∀ᵐ ω ∂P, Tail.clock 2 0 T (pole T 0 γ (after b u)) ω ≠ ∞}
    (j : Tail.Walsh (Unified.Shift.white W b) basis ph h M) :
    ∀ᵐ w ∂P, heatMoment (X (b+s) w) ((T:ℝ)-s) =
      heatMoment (X b w) T + M s w := by
  have ht' : b+s ≤ b+T := by exact add_le_add le_rfl hs.le
  have hr' : ((b+s:ℝ≥0):ℝ) < ((b+T:ℝ≥0):ℝ) := NNReal.coe_lt_coe.mpr (by exact add_lt_add_of_le_of_lt le_rfl hs)
  have hpos : 0 < b+T := add_pos_of_nonneg_of_pos b.2 ht
  have hr : (b:ℝ) < ((b+T:ℝ≥0):ℝ) := by
    rw [NNReal.coe_add]
    exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht)
  obtain ⟨p,l,he⟩ := ((SHEClosed.Actual.gaussian_terminal sol.weakSolution hpos).2 0).2
  obtain ⟨q,k,hb⟩ := sol.smoothed b hr 0
  have pre := Unified.Shift.stopped_local W p l (τ:=fun _ => b)
    (isStoppingTime_const F b) q k
    (by simpa only [Unified.Local17.Poles.poleField,add_zero,SHEClosed.Actual.probe] using
      Unified.Local17.Poles.pole_restrict (ε:=0) (show b ≤ b+T from le_self_add) 0 γ u)
  have shift := (rectangle W b).localIntegral_shift p l
  obtain ⟨pr,lr,hm⟩ := j.scalarize (1:ℝ)
  have post := Unified.Shift.stopped_local (Unified.Shift.white W b)
    (Unified.Shift.realField (τ:=fun _ => b) (isStoppingTime_const F b) p)
    (Unified.Shift.local_shift (fun _ : Ω => b) l) (τ:=fun _ => T)
    (isStoppingTime_const _ T) pr lr (post_probe b T 0 γ u)

  have e : ((b+T:ℝ≥0):ℝ) - b = (T:ℝ) := by rw [NNReal.coe_add,add_sub_cancel_left]
  have e' : ((b+T:ℝ≥0):ℝ) - ((b+s:ℝ≥0):ℝ) = (T:ℝ)-s := by simp
  obtain ⟨q',k',eq⟩ := sol.smoothed (b+s) hr' 0
  have pre' := Unified.Shift.stopped_local W p l (τ:=fun _ => b+s)
    (isStoppingTime_const F (b+s)) q' k'
    (by simpa only [Unified.Local17.Poles.poleField,add_zero,SHEClosed.Actual.probe] using
      Unified.Local17.Poles.pole_restrict (ε:=0) ht' 0 γ u)
  filter_upwards [hb,pre,shift,hm,post,eq,pre'] with w h2 h3 h4 h5 h6 h7 h9
  have heq := (h6 s).trans (h4 (min s T))
  have h8 := (h5 s).trans (congrArg (fun z : ℝ => Real.sqrt 2 * z) heq)
  simp only [Real.inner_apply,one_mul,min_eq_left hs.le] at h8
  rw [h3 b,min_self,e,at_origin] at h2
  rw [h9 (b+s),min_self,e',at_origin] at h7
  rw [h7,h2,h8]
  ring
#print axioms smoothed_white
end SHEUnified.K3.White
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
theorem smoothed_jump (sol : LocalSolution D γ μ X u)
    (b T : ℝ≥0) (ht : 0 < T) (s : ℝ≥0) (hs : s < T) (basis : HilbertBasis ι ℝ ℝ)
    {M : ℝ≥0 → Ω → ℝ}
    (j : Tail.Jump basis (shiftedD D b) (pole T 0 γ (after b u)) 0 T univ M) :
    ∀ᵐ w ∂P, heatMoment (X (b+s) w) ((T:ℝ)-s) =
      heatMoment (X b w) T + M s w := by
  have ht' : b+s ≤ b+T := add_le_add_right hs.le b
  have hr' : ((b+s:ℝ≥0):ℝ) < ((b+T:ℝ≥0):ℝ) := NNReal.coe_lt_coe.mpr (by exact add_lt_add_of_le_of_lt le_rfl hs)
  have hpos : 0 < b+T := add_pos_of_nonneg_of_pos b.2 ht
  have hr : (b:ℝ) < ((b+T:ℝ≥0):ℝ) := by
    rw [NNReal.coe_add]
    exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht)
  obtain ⟨I,hi,he⟩ := ((stable_terminal sol.weakSolution hpos).2 0).2
  obtain ⟨J,hj,hb⟩ := sol.smoothed b hr 0
  have pre : J b =ᵐ[P] I b := by
    apply Local17.Poles.jump_restrict (γ:=γ) (u:=u) (ε:=0) (x:=0)
      (show b ≤ b+T from le_self_add) (N:=D)
    · simpa only [add_zero,terminal] using hi
    simpa only [add_zero] using hj
  have post := (jump_shift (τ:=fun _ => b) (isStoppingTime_const F b) hi).after 0
  rw [shift_mark] at post
  have hu : Paths.PredictableField (later F b).predictable (after b u) :=
    Unified.Shift.field (τ:=fun _ => b) (isStoppingTime_const F b) sol.paths.predictable
  have hjump := j.scalarize (pole_pred hu T 0 γ) MeasurableSet.univ (pole_clock sol b T ht 0) (1:ℝ)
  simp only [Real.inner_apply,one_mul] at hjump

  have e : ((b+T:ℝ≥0):ℝ) - b = (T:ℝ) := by rw [NNReal.coe_add,add_sub_cancel_left]
  have e' : ((b+T:ℝ≥0):ℝ) - ((b+s:ℝ≥0):ℝ) = (T:ℝ)-s := by simp
  obtain ⟨Z,hz,eq⟩ := sol.smoothed (b+s) hr' 0
  have pre' : Z (b+s) =ᵐ[P] I (b+s) := by
    apply Local17.Poles.jump_restrict (γ:=γ) (u:=u) (ε:=0) (x:=0) ht' (N:=D)
    · simpa only [add_zero,terminal] using hi
    simpa only [add_zero] using hz
  filter_upwards [hb,pre,hjump.unique post,eq,pre'] with w h2 h3 h4 h5 h6
  have h7 := h4 s
  simp only [min_eq_left (show (0:ℝ≥0) ≤ s from bot_le),add_zero,sub_self,sub_zero] at h7
  rw [h3,e,at_origin] at h2
  rw [h6,e',at_origin] at h5
  rw [h5,h2,h7]
  ring
#print axioms smoothed_jump
end SHEUnified.K3.Cut