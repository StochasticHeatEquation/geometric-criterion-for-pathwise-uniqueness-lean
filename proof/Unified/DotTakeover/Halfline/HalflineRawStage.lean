import Actual.TapeOrder
import Actual.StageMean
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Unsmoothed
open Stable Limit Driven ProbabilityTheory
variable {M : Tape} {d t : ℝ}
/-- The heat-start profile remains excessive at smoothing d=0: all
heat lags on the integration domain are strictly positive. -/
theorem start_nonneg (μ : FiniteMeasure ℝ) (hd : 0 ≤ d) :
    Excessive (fun t x => HeatStart.evolve μ (t+d) x) := by
  refine ⟨fun t _ => HeatStart.nonneg μ _,?_,?_⟩
  · intro t r hr x
    have hp := sub_pos.mpr hr.2
    exact (HeatStart.integrable μ (add_pos_of_pos_of_nonneg hr.1 hd)).bdd_mul
      ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact heatKernel_le_at_zero hp _)
  · intro t r hr x
    unfold smoothed
    rw [HeatStart.semigroup μ (sub_pos.mpr hr.2) (add_pos_of_pos_of_nonneg hr.1 hd),
      ← add_assoc,sub_add_cancel]

theorem forcing_nonneg (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 ≤ d) (hM : Sparse M)
    (u : Profile) : Excessive (forcing p μ d M u) := by
  obtain ⟨s,hs⟩ := hM
  refine (start_nonneg μ hd).add (v:=Limit.shot (M : Measure Point) (strength p u)) ?_
  let b := fun z : Point => (M : Measure Point).real {z} *
    ((Ioi (0:ℝ≥0)).indicator (fun _ => strength p u z) z.1)
  have hb (z : Point) : 0 ≤ b z := by
    apply mul_nonneg measureReal_nonneg
    apply indicator_nonneg
    exact fun _ _ => mul_nonneg ((Joint.evolution p).bounds _ _).1 (le_max_right _ _)
  have he : Limit.shot (M : Measure Point) (strength p u) =
      fun t x => ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * b z := by
    funext t x
    unfold Limit.shot
    have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
    rw [← hh,setIntegral_finset s IntegrableOn.finset]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_eq_mul,mul_left_comm]
  rw [he]
  exact Excessive.finset s _ (fun z => Excessive.point _ _ _ (hb z))

theorem finite_solution_nonneg (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 ≤ d)
    (hM : Sparse M) (ht : 0 < t) (x : ℝ) :
    0 ≤ field p μ d M t x ∧
    field p μ d M t x = forcing p μ d M (field p μ d M) t x -
      p.c * loss (fun r y => cutoff p.A p.n p.ξ p.γ y (field p μ d M r y)) t x := by
  have he (r : ℝ) (hr : 0 < r) (y : ℝ) :
      field p μ d M r y = solve p (forcing p μ d M (field p μ d M)) r y := by
    obtain ⟨s,hs⟩ := hM
    exact (stabilize p μ d s (hs.mono fun _ hz _ => hz) hr y).2
  have hm : Measurable (Function.uncurry (forcing p μ d M (field p μ d M))) :=
    (forcing_meas p μ d (field_meas p μ d)).comp (f:=fun z => (M,z))
      (measurable_const.prodMk measurable_id)
  rw [he t ht x]
  refine ⟨solve_nonneg p hm (forcing_nonneg p μ hd hM _) ht x,?_⟩
  rw [driven_eq p hm ht x]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  unfold smoothed
  simp_rw [he r hr.1]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)

theorem generated_at_nonneg (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 ≤ d)
    {ω : Ω} (hν : Boxes k (observed D L ω)) {s T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (ht : 0 < s) (h : s ≤ T) (y : ℝ) :
    (generated D L p μ d s ω y : ℝ) =
      field p μ d (history k (observed D L ω) T) s y := by
  rw [generated,field_past p μ d (history_past hν h) (NNReal.coe_pos.mpr ht),
    Real.coe_toNNReal _ (finite_solution_nonneg p μ hd hs (NNReal.coe_pos.mpr ht) y).1]

variable {a γ : ℝ} (μ : FiniteMeasure ℝ) (b : SHEClosed.Conditional.Scheme a) (hk : 0 < k)
    (hg : γ ∈ Icc (0:ℝ) 1)

def rawStage := generated D L (recipe L b hk hg) μ 0

theorem raw_pred [F.IsComplete P] :
    Paths.PredictableField F.predictable (rawStage D L μ b hk hg) :=
  generated_pred D L _ _ _

theorem matching_shot_zero {ω : Ω} (hν : Boxes k (observed D L ω)) {T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (ν : Measure Point) (x : ℝ) :
    let p := recipe L b hk hg
    let M := history k (observed D L ω) T
    Limit.shot ν (marked b γ k (rawStage D L μ b hk hg) ω) T x =
      Limit.shot ν (strength p (field p μ 0 M)) T x := by
  intro p M
  rw [past_shot,past_shot]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (earlier_meas (T:ℝ))] with z hz
  have he : (rawStage D L μ b hk hg z.1 ω z.2.1 : ℝ) = field p μ 0 M z.1 z.2.1 :=
    generated_at_nonneg D L p μ le_rfl hν hs hz.1 (NNReal.coe_lt_coe.mp hz.2).le _
  unfold marked strength
  rw [← he]
  have hr := recipe_coeff L b hk hg z.2.1 (rawStage D L μ b hk hg z.1 ω z.2.1)
  exact congrArg (fun a => heatKernel _ _ * (a * max z.2.2 0)) hr.symm

theorem pointwise_raw {ω : Ω} (hν : Boxes k (observed D L ω)) {T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (hT : 0 < T) (x : ℝ) :
    let v := rawStage D L μ b hk hg
    (v T ω x : ℝ) = HeatStart.evolve μ T x +
      Limit.shot (observed D L ω) (marked b γ k v ω) T x -
      Limit.shot (select L (intensity α)) (marked b γ k v ω) T x := by
  intro v
  let p := recipe L b hk hg
  let M := history k (observed D L ω) T
  have he : (v T ω x : ℝ) = field p μ 0 M T x :=
    generated_at_nonneg D L p μ le_rfl hν hs hT le_rfl x
  have hw (z : Point) (h : ¬ |z.2.1| ≤ (k:ℝ)) : marked b γ k v ω z = 0 := by
    simp [marked,SHEClosed.Conditional.coefficient,h]
  rw [he,← shot_sector hν _ hw,matching_shot_zero D L μ b hk hg hν hs,
    matching_shot_zero D L μ b hk hg hν hs,compensator,← recipe_mean L b hk hg]
  simpa [forcing,add_zero] using (finite_solution_nonneg p μ le_rfl hs (NNReal.coe_pos.mpr hT) x).2

#print axioms finite_solution_nonneg
#print axioms generated_at_nonneg
#print axioms raw_pred
#print axioms pointwise_raw
end SHEClosed.Actual.Takeover.Unsmoothed
