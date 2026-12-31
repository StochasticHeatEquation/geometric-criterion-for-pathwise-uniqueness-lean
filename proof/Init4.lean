import Assembly4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}
theorem zeroCurve (f : ℕ → ℝ) : curve 19 0 f = f 0 := by
  rw [binomial,sum_eq_single 0]
  · norm_num [basis]
  · intro i _ h
    simp [basis,zero_pow h]
  · simp

theorem zeroField (b : Box) (q : Q) (x y : ℝ) :
    B b (key q) 0 = fields (B b) (d b) 0 x y (key q) := by
  unfold fields
  split
  · next h =>
    unfold R paperTransform paperShift
    simp [value_curve,zeroCurve,dz b _ h]
  · exact (zeroCurve _).symm

end CertBatch
