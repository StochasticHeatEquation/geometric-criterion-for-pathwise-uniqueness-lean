import Unified.Laplace30.OrderFinite
import CutoffMoments

/-! Recover both hypotheses on the independent side of the L22
first-moment comparison, on the original completed Poisson space. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory14 Unified.Theory14.Dual Unified.Theory14.Source.Lift
open SHEUnified.R3
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
open Theory13.DC30 (Law Moment dualSize)
variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {V W : Family L}

def dualPath (L : Model D) (f : Start D) (V : Family L) (t : ℝ) (ω : Space L) :=
  V f (t.toNNReal,ω)

theorem dual_law (h : Strong L V W) (f : Start D) (T : ℝ≥0) :
    Law (Q L) D T (dualPath L f V) := by
  refine ⟨fun t _ => (h.adapted f t.toNNReal).mono (Filtration.le _ _) le_rfl,
    fun t _ => ae_of_all _ fun ω i _ => (h.nonnegative f _ i).1,?_⟩
  intro s hs
  let I := (window_axis (L := L) (projection_preserving D (endless L)) T).toSite.input
  let A := (univ : Set ↥D) ×ˢ ({s.toNNReal} : Set ℝ≥0) ×ˢ (univ : Set (ℝ × ℝ))
  have ma : MeasurableSet A := MeasurableSet.univ.prod
    ((measurableSet_singleton _).prod MeasurableSet.univ)
  have hz : intensity L T A = 0 := by
    unfold A
    rw [intensity,Measure.prod_prod,Measure.prod_prod,dt_singleton,zero_mul,mul_zero]
  filter_upwards [h.paths,I.avoid ma hz] with ω hd hn
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : i ∈ D
  · rcases hs.1.eq_or_lt with he|hp
    · subst s
      exact (right_real (s:=0) ((hd.1 f).right _ i hi)).mono Icc_subset_Ici_self
    · refine ((hd.1 f).drift s hp ?_ i hi).continuousAt.continuousWithinAt
      intro p hm he
      have ht : p.2.1 = s.toNNReal := by simp [← he]
      have hw : (⟨p.1,hm.1⟩,p.2) ∈ points D
          (positive (window T (driver (projection D (endless L))))) ω := by
        change 1 ≤ positive (window T (driver (projection D (endless L)))) p.1 ω {p.2}
        rw [positive_atom _ _ _ hm.2.2.2.2.1]
        exact window_atom.mpr ⟨hm.2.1,NNReal.coe_le_coe.mp (he.trans_le hs.2)⟩
      exact hn hw ⟨mem_univ _,ht,mem_univ _⟩
  · have eq : ∀ r : ℝ, dualPath L f V r ω i = 0 := fun r => (h.exterior f _ i hi).1
    simp only [eq]
    exact tendsto_const_nhds

theorem dual_initial (h : Strong L V W) (f : Start D) :
    ∀ᵐ ω ∂Q L, dualPath L f V 0 ω = Theory13.ext0 D f.val := by
  filter_upwards with ω
  funext i
  by_cases hi : i ∈ D
  · simpa only [dualPath,Real.toNNReal_zero,Theory13.ext0,ite_eq_left hi] using h.initial f ω i hi
  · exact (h.exterior f _ i hi).1.trans (ite_eq_right hi).symm

theorem dual_moment (h : Strong L V W) (f : Start D) (T : ℝ≥0) :
    Moment (Q L) T (dualPath L f V) (dualSize D) := by
  have hj : Measurable (Function.uncurry (dualPath L f V)) :=
    (h.joint f).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have eq (s : ℝ) (ω) : dualSize D (dualPath L f V s ω) =
      1 + mass L (V f (s.toNNReal,ω)) / L.l := by
    rw [dualSize,mass,mul_div_cancel_left₀ _ L.hl.ne']
    exact congrArg (fun y : ℝ => 1 + y) (Finset.sum_congr rfl fun i _ =>
      Real.norm_of_nonneg (h.nonnegative f (s.toNNReal,ω) i).1)
  have fixed (s : ℝ) : Integrable (fun ω => dualSize D (dualPath L f V s ω)) (Q L) := by
    simp_rw [eq]
    exact (integrable_const _).add ((h.mean f _).1.div_const _)
  refine ⟨hj,fun s _ => fixed s,?_⟩
  have hm : Measurable (dualSize D) := by unfold dualSize; fun_prop
  refine Integrable.of_bound ((hm.comp hj).stronglyMeasurable.integral_prod_right'
    (ν := Q L)).aestronglyMeasurable (1 + mass L f.val / L.l) ?_
  filter_upwards with t
  have nn : 0 ≤ ∫ ω, dualSize D (dualPath L f V t ω) ∂Q L :=
    integral_nonneg (fun _ => add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  rw [Real.norm_of_nonneg nn]
  simp_rw [eq]
  rw [integral_add (integrable_const _) ((h.mean f _).1.div_const _),
    integral_const,probReal_univ,one_smul,integral_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (h.mean f _).2 L.hl.le) _

end Unified.Laplace30.DualOrder.Lattice
