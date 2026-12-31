import G19RotSlab
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}

def RotApprox (W : WhiteNoise P F) (X : Ω → ℝ) (v : Ω → ℝ) (r : ℕ → GridRep P F) :=
  ∀ᵐ w ∂P, Tendsto (fun n => (r n).grid.integral (r n).data W w) atTop (𝓝 (X w)) ∧
    Tendsto (fun n => budget (r n).grid (r n).data w) atTop (𝓝 (v w))

theorem rot_budget_transfer (W : WhiteNoise P F) (r : GridRep P F)
    (S : Finset ℝ≥0) (hS : r.grid.endpoints ⊆ S) (w : Ω) :
    budget (ElementaryGrid.boundaryGrid S) (r.grid.transfer hS r.data) w =
      budget r.grid r.data w := by
  rw [budget_eq W,budget_eq W]
  apply congrArg (fun g => pathSq g w)
  funext p
  exact r.grid.field_transfer hS r.data p.1 p.2.1 p.2.2

theorem RotApprox.transfer {X v : Ω → ℝ} {r : ℕ → GridRep P F} (ha : RotApprox W X v r)
    (S : ℕ → Finset ℝ≥0) (hS : ∀ n, (r n).grid.endpoints ⊆ S n) :
    RotApprox W X v (fun n =>
      ⟨(S n).card,ElementaryGrid.boundaryGrid (S n),(r n).grid.transfer (hS n) (r n).data⟩) := by
  filter_upwards [ha,ae_all_iff.mpr fun n =>
    (r n).grid.integral_transfer (hS n) (r n).data W] with w hw he
  exact ⟨hw.1.congr he,hw.2.congr fun n => (rot_budget_transfer W (r n) (S n) (hS n) w).symm⟩

variable {H K : Scalar Ω}
theorem rot_joint_sequences (W B : WhiteNoise P F) (ph : PredictableField F H)
    (lh : MemLp (zeroExtendField H) 2 (Gaussian.WalshExp.full P))
    (pk : PredictableField F K) (lk : MemLp (zeroExtendField K) 2 (Gaussian.WalshExp.full P)) :
    ∃ (d : ℕ → ℕ) (G : ∀ n, ElementaryGrid (d n)) (a b : ∀ n, (G n).Data P F),
      RotApprox W (predictableIntegral W ph lh) (pathSq (zeroExtendField H))
        (fun n => ⟨d n,G n,a n⟩) ∧
      RotApprox B (predictableIntegral B pk lk) (pathSq (zeroExtendField K))
        (fun n => ⟨d n,G n,b n⟩) := by
  obtain ⟨r,hr⟩ := seq_limit W ph lh
  obtain ⟨z,hz⟩ := seq_limit B pk lk
  let S := fun n => (r n).grid.endpoints ∪ (z n).grid.endpoints
  refine ⟨fun n => (S n).card,fun n => ElementaryGrid.boundaryGrid (S n),
    fun n => (r n).grid.transfer Finset.subset_union_left (r n).data,
    fun n => (z n).grid.transfer Finset.subset_union_right (z n).data,?_,?_⟩
  · exact RotApprox.transfer (r:=r) (W:=W) hr S (fun _ => Finset.subset_union_left)
  · exact RotApprox.transfer (r:=z) (W:=B) hz S (fun _ => Finset.subset_union_right)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.RotApprox
#print axioms SHEUnified.Group19.Triangle.RotApprox
#check @SHEUnified.Group19.Triangle.rot_budget_transfer
#print axioms SHEUnified.Group19.Triangle.rot_budget_transfer
#check @SHEUnified.Group19.Triangle.RotApprox.transfer
#print axioms SHEUnified.Group19.Triangle.RotApprox.transfer
#check @SHEUnified.Group19.Triangle.rot_joint_sequences
#print axioms SHEUnified.Group19.Triangle.rot_joint_sequences

