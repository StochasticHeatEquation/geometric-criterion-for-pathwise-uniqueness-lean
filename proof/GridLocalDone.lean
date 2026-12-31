import GridBanach

/-! Nonnegative linear meshes for the given predictable random multiplier.
This removes the last finite-mesh assumption from white_from_mesh. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open scoped Unified.Conv
open Unified.Theory12 (planeNoise window_pred frame frame_value frame_confined cellField
  cell sites stair_inside stair_outside)
open Unified.Theory12.DC30 (Feedback action action_pred action_eq act_mem act_confined liftPlane
  solve_grid)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert} {W : WhiteNoise P F}
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem unit_act_pred (pb : Tail.Pred F (readField b)) :
    PredictableField F (liftPlane (act whiteCap b)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => unitInput b q.1.1 q.1.2 q.2) :=
    unit_pred pb
  have p : PredictableField F (fun s ω y => Real.sqrt 2 * min whiteCap (max (unitInput b s ω y) 0)) :=
    measurable_const.mul (measurable_const.min (h.max measurable_const))
  have he : liftPlane (act whiteCap b) =
      (fun s ω y => Real.sqrt 2 * min whiteCap (max (unitInput b s ω y) 0)) := by
    funext s ω y
    simp [liftPlane,act,frame,zeroExtendField,unitInput]
  rw [he]
  exact p

theorem pos_mesh (W : WhiteNoise P F) (pb : Tail.Pred F (readField b)) :
    PositiveMeshes W b := by
  have p := unit_act_pred pb
  have hB : 0 ≤ whiteCap := (threshold_pos _ _).le
  have bc := act_le hB b
  have mc := act_meas whiteCap pb
  have fb : Feedback P F 1 ((Real.sqrt 2 * whiteCap)^2) (action (act whiteCap b)) := by
    refine ⟨fun q => action_pred p q, fun q i => ?_, fun H => ?_, fun H V z => ?_⟩
    · rw [action_eq]
      exact act_mem mc bc q i
    · rw [action_eq]
      exact act_confined _ _ _
    · rw [action_eq,action_eq,Pi.mul_apply,Pi.mul_apply,← mul_sub,mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((bc z).trans (le_abs_self _))) (sq_nonneg _)
  intro μ n
  have hn : 0 < n+2 := by omega
  obtain ⟨X,J,d,i⟩ := solve_grid W (μ : Measure ℝ) hn zero_lt_one fb
  rw [action_eq] at d
  have q := d.toDriven.predict hn
  have mx := (window_pred 1 q).measurable_zeroExtend
  have im := act_mem mc bc q i
  refine ⟨frame 1 (cellField X),mx,frame_confined _ _,im,
    ae_of_all _ (fun _ hp => d.grid hn (mc.mul mx) (act_confined _ _ _) hp),?_⟩
  have h := d.toDriven.nonneg hn p bc (by positivity) im EventuallyEq.rfl
  have h' : ∀ᵐ z ∂planeNoise P, ∀ t ≤ (1:ℝ≥0), ∀ i, 0 ≤ X t z.2.1 i :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [h'] with z hz
  rw [frame_value]
  split
  · rename_i ht
    have h1 : z.1.toNNReal ≤ (1:ℝ≥0) := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ ht.1.le,NNReal.coe_one] using
        (show ((z.1.toNNReal : ℝ≥0) : ℝ) ≤ 1 by rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2.le)
    unfold cellField
    by_cases hx : cell (n+2) z.2.2 ∈ sites (n+2)
    · let i : sites (n+2) := ⟨_,hx⟩
      have e : cell (n+2) z.2.2 = i.val := rfl
      rw [stair_inside e]
      exact hz _ h1 i
    · rw [stair_outside hx]
  · exact le_rfl

theorem white_initial_done
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) 
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P 2 R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    ∃ (V : Ω → Field) (Z : ℝ≥0 → Ω → Hilbert) (pv : Tail.Pred F (readField V))
      (iv : FiniteWeighted P 2 V),
      Tail.Walsh W e (driver_pred (linear_pred pb pv))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) Z ∧
      Mild P (signedStart σ) Z V ∧
      Estimates P F σ U V R 2 (errorCost (Tail.gaussConst 1)) := by
  exact white_from_mesh he hi hb pb (fun n => pos_mesh W (cut_pred n pb)) iu ir pr hu j

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.pos_mesh
#print axioms Unified.Local20.DC30.pos_mesh
#check Unified.Local20.DC30.white_initial_done
#print axioms Unified.Local20.DC30.white_initial_done
