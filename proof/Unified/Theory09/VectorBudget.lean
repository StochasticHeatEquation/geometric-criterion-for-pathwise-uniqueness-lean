import Unified.Theory09.JointProjection
import Unified.Theory09.MarkComp

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {B : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}
variable {b : ι → ℝ → ℝ}
open Laplace

def jumpSize (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ) (z : Ω × Point) :=
  ‖markVector γ u b z‖

theorem jumpSize_pred (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i)) :
    MarkedPredictable F (jumpSize γ u b) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => markVector γ u b (p.1.2,p.1.1,p.2)) :=
    Measurable.of_eval fun i => markField_predictable S.paths.predictable γ
      (hb i).1.continuous.measurable
  exact hm.norm

theorem jumpSize_local (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i)) :
    LocalCost a P (jumpSize γ u b) := by
  let v := fun i (z : Ω × Point) => markField γ u (b i) z.1 z.2
  have hi (i) : LocalCost a P (v i) := by
    obtain ⟨_,_,h,_⟩ := S.equation _ (hb i)
    exact h.localCost
  have hp (i) : MarkedPredictable F (v i) :=
    markField_predictable S.paths.predictable γ (hb i).1.continuous.measurable
  intro t
  filter_upwards [ae_all_iff.mpr fun i => hi i t] with ω hw
  have he : (∑ i, spent a (v i) ω t) < ∞ := ENNReal.sum_lt_top.mpr fun i _ => hw i
  apply lt_of_le_of_lt _ he
  unfold spent
  rw [← lintegral_finsetSum (f := fun i p => Stable.cost (v i (ω,p))) _
    (fun i _ => cost_cont.measurable.comp
      ((hp i).measurable.comp (measurable_prodMk_left (x := ω))))]
  exact lintegral_mono fun p => vector_cost_sum (markVector γ u b (ω,p))

theorem jumpSize_int [F.IsComplete P] [F.IsRightContinuous] (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ M ∈ ({D.N ω,intensity a} : Set (Measure Point)),
      IntegrableOn (fun p => (Stable.cost (jumpSize γ u b (ω,p))).toReal) (before t) M := by
  obtain ⟨_,hi,_⟩ := (D.exists_compensated_iff (jumpSize_pred S hb)).mpr (jumpSize_local S hb)
  exact cost_on_marks hi

theorem band_jump_control (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (θ : Ω → ℝ≥0) (ω : Ω) (p : Point) (hp : p.1 ≤ θ ω) (n : ℕ) :
    ‖markBand a θ γ u b n (ω,p)‖ ≤ jumpSize γ u b (ω,p) := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have hv := markField_predictable S.paths.predictable γ (hb i).1.continuous.measurable
  simp only [markBand,bandTest,closedBand_inclusive _ _ _ _ _ _ hp,Real.norm_eq_abs]
  exact ((canonical hv a).dom n (ω,p)).trans
    ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (markVector γ u b (ω,p)) i))

omit [Fintype ι] in
theorem band_jump_limit (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i))
    (θ : Ω → ℝ≥0) (ω : Ω) (p : Point) (hp : p.1 ≤ θ ω) :
    Tendsto (fun n => markBand a θ γ u b n (ω,p)) atTop (𝓝 (markVector γ u b (ω,p))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hv := markField_predictable S.paths.predictable γ (hb i).1.continuous.measurable
  simp only [markBand,bandTest,closedBand_inclusive _ _ _ _ _ _ hp]
  exact (canonical hv a).lim (ω,p)

end Unified.Theory09
