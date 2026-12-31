import Unified.Theory05.GridResidual
import Unified.Theory05.GridDrift

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable [IsProbabilityMeasure P] {C : ℝ} (h : Bounded X q F P C) (f : RealTest)

def value (X q : ℝ≥0 → Ω → ℝ) (f : RealTest) (u : ℝ≥0) (ω : Ω) :=
  f.f (q u ω) (X u ω)

def term (X q : ℝ≥0 → Ω → ℝ) (f : RealTest) (u v : ℝ≥0) (ω : Ω) :=
  f.fx (q u ω) (X u ω) * diff X u v ω + f.fxx (q u ω) (X u ω) / 2 * err X q u v ω

include h in
theorem value_int (u : ℝ≥0) : Integrable (value X q f u) P := by
  obtain ⟨D,_,hd⟩ := majorant f.cont C
  apply (integrable_const D).mono' (((value_meas h f.cont u).mono (F.le _) le_rfl).aestronglyMeasurable)
  filter_upwards [h.paths] with ω hp
  rw [Real.norm_eq_abs]
  exact hd _ _ (hp.2.2.2 u).2 (hp.2.2.2 u).1

include h in
theorem step_center (hst : s ≤ t) :
    Integrable (term X q f s t) P ∧
    ∀ A, MeasurableSet[F s] A → (∫ ω in A, term X q f s t ω ∂P) = 0 := by
  obtain ⟨D,_,hd⟩ := majorant f.cx C
  obtain ⟨B,_,hb⟩ := majorant (f := fun a x => f.fxx a x / 2) (f.cxx.div_const 2) C
  obtain ⟨hi,he⟩ := center h.hx hst (value_meas h f.cx s)
    (h.paths.mono fun ω hp => hd _ _ (hp.2.2.2 s).2 (hp.2.2.2 s).1)
  obtain ⟨hj,hg⟩ := residual_center h hst
    (value_meas h (g := fun a x => f.fxx a x / 2) (f.cxx.div_const 2) s)
    (h.paths.mono fun ω hp => hb _ _ (hp.2.2.2 s).2 (hp.2.2.2 s).1)
  exact ⟨hi.add hj,fun A ha => by
    unfold term
    rw [integral_add hi.integrableOn hj.integrableOn,he A ha,hg A ha,add_zero]⟩

omit [IsProbabilityMeasure P] in
include h in
theorem sum_int [IsFiniteMeasure P] (M : Mesh s t) (k : ℕ) : Integrable (driftSum X q f M k) P := by
  obtain ⟨D,hb⟩ := sum_bound h f M
  apply (integrable_const D).mono' (((sum_meas h f M k).mono (F.le _) le_rfl).aestronglyMeasurable)
  filter_upwards [hb] with ω hp
  rw [Real.norm_eq_abs]
  exact hp k

include h in
theorem finite_formula (M : Mesh s t) (k : ℕ) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫ ω in A, residual X q f M k ω ∂P) =
      (∫ ω in A, value X q f t ω ∂P) - (∫ ω in A, value X q f s ω ∂P) -
      ∫ ω in A, driftSum X q f M k ω ∂P := by
  let U (i : ℕ) := term X q f (M.p k i) (M.p k (i+1))
  let V (ω : Ω) := ∑ i ∈ Finset.range (k+1), U i ω
  have hi (i) : Integrable (U i) P := (step_center h f (M.mono k (Nat.le_succ i))).1
  have hv : Integrable V P := integrable_finsetSum _ (fun i _ => hi i)
  have he : (∫ ω in A, V ω ∂P) = 0 := by
    unfold V
    rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
    exact Finset.sum_eq_zero fun i hii =>
      (step_center h f (M.mono k (Nat.le_succ i))).2 A
        (F.mono ((M.ends k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hii))).1) A ha)
  have hid : residual X q f M k = fun ω =>
      value X q f t ω - value X q f s ω - V ω - driftSum X q f M k ω := by
    funext ω
    rw [← M.telescope (fun u => value X q f u ω) k]
    simp only [residual,totals,Mesh.total,remainder,V,U,term,value,diff,err,
      driftSum,velocity,Finset.sum_sub_distrib]
  have hi₁ : Integrable (fun ω => value X q f t ω - value X q f s ω) P :=
    (value_int h f t).sub (value_int h f s)
  have hi₂ : Integrable (fun ω => value X q f t ω - value X q f s ω - V ω) P := hi₁.sub hv
  rw [hid]
  dsimp only
  rw [integral_sub hi₂.integrableOn (sum_int h f M k).integrableOn,
    integral_sub hi₁.integrableOn hv.integrableOn,integral_sub (value_int h f t).integrableOn (value_int h f s).integrableOn,
    he,sub_zero]

include h in
theorem error_tends (M : Mesh s t) (A : Set Ω) :
    Tendsto (fun k => ∫ ω in A, residual X q f M k ω ∂P) atTop (𝓝 0) := by
  obtain ⟨hi,hl⟩ := residual_limit M h f
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hl
  exact (norm_integral_le_integral_norm _).trans (by
    simp only [Real.norm_eq_abs]
    exact setIntegral_le_integral (hi k).abs (ae_of_all _ (fun _ => abs_nonneg _)))

variable [F.IsComplete P]

include h in
theorem formula : Martingale (f.correct X q) F P := by
  have hi (u) : Integrable (f.correct X q u) P := (value_int h f u).sub (drift_int h f u)
  refine ⟨fun u => (correct_meas h f u).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (correct_meas h f s).aestronglyMeasurable).symm
  intro A hA _
  let M := mesh hst
  have hl := (error_tends h f M A).congr (fun k => finite_formula h f M k hA)
  have he := tendsto_nhds_unique hl (tendsto_const_nhds.sub (drift_integral h f M A))
  rw [integral_sub (drift_int h f t).integrableOn (drift_int h f s).integrableOn] at he
  change (∫ ω in A, value X q f s ω - driftAt X q f s ω ∂P) =
    ∫ ω in A, value X q f t ω - driftAt X q f t ω ∂P
  rw [integral_sub (value_int h f s).integrableOn (drift_int h f s).integrableOn,
    integral_sub (value_int h f t).integrableOn (drift_int h f t).integrableOn]
  linarith

#print axioms formula
end Theory05.Walsh.Grid
