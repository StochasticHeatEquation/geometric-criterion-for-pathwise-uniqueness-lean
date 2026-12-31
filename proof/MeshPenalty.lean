import MassGrowth

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Finset SHEUnified.Group09
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d K : ℝ} {J : ℕ}


def meshScale (i : ℕ) : ℝ≥0 := ((2:ℝ≥0)^i)⁻¹

def meshTime (J i : ℕ) := meshScale i - meshScale J

theorem mesh_scale_real (i : ℕ) : (meshScale i : ℝ) = scale i := by
  simp [meshScale,scale_eq]

theorem mesh_time_node (J i : ℕ) : meshTime J i = node J i := by
  unfold node start meshTime
  rw [← mesh_scale_real,← mesh_scale_real]
  norm_cast

theorem mesh_time_zero (J : ℕ) : meshTime J 0 = (1 - scale J).toNNReal := by
  rw [mesh_time_node,node,start,scale_eq 0]
  norm_num

theorem mesh_ell (J i : ℕ) (a : ℝ) (X Y : Paths.Process Ω) (w : Ω) :
    Real.log (Local16.massDifference X Y w (meshTime J i) / (meshScale i : ℝ)^a) =
       ell J a (size X Y w) i := by
  rw [mesh_scale_real,mesh_time_node]
  rfl

def meshPenalty (X Y : Paths.Process Ω) (J : ℕ) (a p : ℝ) (w : Ω) :=
  ((Finset.range (J+1)).sup fun i => Real.toNNReal
    (-Real.log (Local16.massDifference X Y w (meshTime J i) / (meshScale i : ℝ)^a)
      - p*i) : ℝ≥0)

theorem penalty_le_deficit (J : ℕ) (a p : ℝ) (X Y : Paths.Process Ω) (w : Ω) :
    (meshPenalty X Y J a p w : ℝ) ≤ deficit J p (ell J a (size X Y w)) := by
  let L := deficit J p (ell J a (size X Y w))
  have hL : 0 ≤ L := deficit_nn _ _ _
  change _ ≤ L
  rw [← Real.coe_toNNReal _ hL,NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i hi
  apply Real.toNNReal_mono
  rw [mesh_ell]
  exact (le_max_right _ _).trans (deficit_ge p _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end SHEUnified.DC30
end
#check SHEUnified.DC30.mesh_scale_real
#print axioms SHEUnified.DC30.mesh_scale_real
#check SHEUnified.DC30.mesh_time_node
#print axioms SHEUnified.DC30.mesh_time_node
#check SHEUnified.DC30.mesh_time_zero
#print axioms SHEUnified.DC30.mesh_time_zero
#check SHEUnified.DC30.mesh_ell
#print axioms SHEUnified.DC30.mesh_ell
#check SHEUnified.DC30.penalty_le_deficit
#print axioms SHEUnified.DC30.penalty_le_deficit
