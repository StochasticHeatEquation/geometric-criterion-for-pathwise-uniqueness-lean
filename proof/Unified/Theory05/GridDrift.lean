import Unified.Theory05.GridStieltjes
import Unified.Theory05.GridCell

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable {C : ℝ} (h : Bounded X q F P C) (f : RealTest)

def velocity (X q : ℝ≥0 → Ω → ℝ) (f : RealTest) (ω : Ω) (u : ℝ≥0) :=
  f.drift (q u ω) (X u ω)

theorem cont_drift (f : RealTest) : Continuous (Function.uncurry f.drift) :=
  f.ca.add (f.cxx.div_const 2)

def driftSum (X q : ℝ≥0 → Ω → ℝ) (f : RealTest) (M : Mesh s t) (k : ℕ) (ω : Ω) :=
  M.total (fun u v => velocity X q f ω u * (q v ω - q u ω)) k

def driftAt (X q : ℝ≥0 → Ω → ℝ) (f : RealTest) (u : ℝ≥0) (ω : Ω) :=
  primitive (fun r => q r ω) (velocity X q f ω) u

include h in
theorem value_meas {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (u : ℝ≥0) :
    Measurable[F u] (fun ω => g (q u ω) (X u ω)) :=
  hg.measurable.comp ((h.meas u).prodMk (h.hx.1 u).measurable)

include h in
theorem sum_meas (M : Mesh s t) (k : ℕ) :
    Measurable[F t] (driftSum X q f M k) := by
  unfold driftSum Mesh.total
  apply Finset.measurable_fun_sum
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := M.ends k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  exact ((value_meas h (cont_drift f) _).mono (F.mono (h₁.trans h₂)) le_rfl).mul
    (((h.meas _).mono (F.mono h₂) le_rfl).sub ((h.meas _).mono (F.mono (h₁.trans h₂)) le_rfl))

include h in
theorem sum_bound (M : Mesh s t) :
    ∃ D : ℝ, ∀ᵐ ω ∂P, ∀ k, |driftSum X q f M k ω| ≤ D := by
  obtain ⟨D,hD,hb⟩ := majorant (cont_drift f) C
  refine ⟨D * (2*C),?_⟩
  filter_upwards [h.paths] with ω hp k
  have hh := hp.2.2.2
  have he : q t ω - q s ω ≤ 2*C := by
    linarith [(abs_le.mp (hh t).2).2,(abs_le.mp (hh s).2).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hD)
  rw [← M.telescope (fun r => q r ω) k]
  unfold driftSum Mesh.total velocity
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have hz := sub_nonneg.mpr (hp.2.2.1 (M.mono k (Nat.le_succ i)))
  rw [abs_mul,abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_right (hb _ _ (hh _).2 (hh _).1) hz

include h in
theorem sum_limit (M : Mesh s t) : ∀ᵐ ω ∂P,
    Tendsto (fun k => driftSum X q f M k ω) atTop (𝓝 (driftAt X q f t ω - driftAt X q f s ω)) := by
  filter_upwards [h.paths] with ω hp
  have hv : Continuous (velocity X q f ω) := (cont_drift f).comp (hp.2.1.prodMk hp.1)
  exact approx M hp.2.2.1 hp.2.1 hv

variable [F.IsComplete P]

include h in
theorem drift_meas (t : ℝ≥0) : Measurable[F t] (driftAt X q f t) := by
  have h0 : driftAt X q f 0 = 0 := by funext ω; simp [driftAt,primitive]
  have he := sum_limit h f (mesh (show (0:ℝ≥0) ≤ t from bot_le))
  simp only [h0,Pi.zero_apply,sub_zero] at he
  exact limit_meas (sum_meas h f _) he

include h in
theorem correct_meas : Adapted F (f.correct X q) :=
  fun u => (value_meas h f.cont u).sub (drift_meas h f u)

variable [IsProbabilityMeasure P]

omit [F.IsComplete P] in
include h in
theorem drift_integral (M : Mesh s t) (A : Set Ω) :
    Tendsto (fun k => ∫ ω in A, driftSum X q f M k ω ∂P) atTop
      (𝓝 (∫ ω in A, driftAt X q f t ω - driftAt X q f s ω ∂P)) := by
  obtain ⟨D,hb⟩ := sum_bound h f M
  refine tendsto_integral_of_dominated_convergence (fun _ => D)
    (fun k => ((sum_meas h f M k).mono (F.le _) le_rfl).aestronglyMeasurable.restrict)
    (integrable_const _) ?_ (ae_restrict_of_ae (sum_limit h f M))
  intro k
  filter_upwards [ae_restrict_of_ae hb] with ω hh
  exact (Real.norm_eq_abs _).trans_le (hh k)

include h in
theorem drift_int (t : ℝ≥0) : Integrable (driftAt X q f t) P := by
  let M := mesh (show (0:ℝ≥0) ≤ t from bot_le)
  obtain ⟨D,hD⟩ := sum_bound h f M
  refine (integrable_const D).mono'
    (((drift_meas h f t).mono (F.le t) le_rfl).aestronglyMeasurable) ?_
  filter_upwards [hD,sum_limit h f M] with ω hb ht
  have h0 : driftAt X q f 0 ω = 0 := by simp [driftAt,primitive]
  rw [h0,sub_zero] at ht
  rw [Real.norm_eq_abs]
  exact le_of_tendsto' ht.abs hb

#print axioms drift_meas
end Theory05.Walsh.Grid
