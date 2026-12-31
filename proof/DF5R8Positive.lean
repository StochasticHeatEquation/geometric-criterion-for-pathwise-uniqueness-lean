import DF5R8Mesh
import DF5R3WalshWitness

/-! Positive solution with the prescribed white noise and an arbitrary
F₀-measurable, integrable-mass, nonnegative random initial measure. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open Unified.Theory12 (frame window window_pred)
open Unified.Theory12.DC30 (liftPlane l16_linear_grid)
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {b : Ω → Field} {ι : Type*} [Countable ι]

theorem l16_clip_pred (B : ℝ) (pb : Tail.Pred F (readField b)) :
    PredictableField F (liftPlane (act B b)) := by
  have h : liftPlane (act B b) = fun s ω y =>
      Real.sqrt 2 * min B (max (window 1 (readField b) s ω y) 0) := by
    funext s ω y
    simp [liftPlane,act,frame,zeroExtendField]
  rw [h]
  have p := window_pred 1 (show PredictableField F (readField b) from pb)
  exact measurable_const.mul (measurable_const.min (Measurable.max p measurable_const))

variable [F.IsComplete P] [F.IsRightContinuous]

theorem l16_positive_meshes (W : WhiteNoise P F) (pb : Tail.Pred F (readField b)) :
    PositiveMeshes W b := by
  have h : 0 ≤ whiteCap := (threshold_pos _ _).le
  intro μ n
  exact l16_linear_grid W (μ : Measure ℝ) (n:=n+2) (by omega)
    (act_meas whiteCap pb) (l16_clip_pred whiteCap pb)
    (act_le h b) (mul_nonneg (Real.sqrt_nonneg _) h)

theorem l16_deterministic_sign (W : WhiteNoise P F) (e : HilbertBasis ι ℝ Hilbert)
    (hb : Coefficient P whiteThreshold b) (pb : Tail.Pred F (readField b)) :
    DeterministicSign W e b := by
  obtain ⟨s,hs,⟨d⟩⟩ := Tail.basis_exists Conv.Space
  let : Countable s := hs.to_subtype
  refine deterministic_of_compact hb pb ?_
  intro n
  have h := cut_coeff n (threshold_pos _ _).le hb
  have p := cut_pred n pb
  exact deterministic_of_mesh d e (Nat.cast_nonneg n) h.1 h.2 p
    (scalar_rows W d h.1 p) (l16_positive_meshes W p)

theorem l16_white_positive (W : WhiteNoise P F) (e : HilbertBasis ι ℝ Hilbert) :
    WhitePositive W e := by
  intro b ξ hξ iξ hb pb
  obtain ⟨X,N,px,ix,k,hx⟩ := construct_white e W (start_meas hξ)
    (start_int (hξ.mono (F.le 0) le_rfl) iξ) hb pb
  have hn := random_positive hξ iξ hb pb (l16_deterministic_sign W e hb pb) px ix k hx
  obtain ⟨_,_,hk⟩ := k
  exact ⟨X,N,px,ix,hx,hk,hn⟩

end Unified.Local20.DC30

#check @Unified.Local20.DC30.l16_clip_pred
#print axioms Unified.Local20.DC30.l16_clip_pred
#check @Unified.Local20.DC30.l16_positive_meshes
#print axioms Unified.Local20.DC30.l16_positive_meshes
#check @Unified.Local20.DC30.l16_deterministic_sign
#print axioms Unified.Local20.DC30.l16_deterministic_sign
#check @Unified.Local20.DC30.l16_white_positive
#print axioms Unified.Local20.DC30.l16_white_positive
