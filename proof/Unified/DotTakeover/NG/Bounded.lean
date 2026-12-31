import Unified.Theory05.GridIto
import Unified.Theory09.ProductLimit
import Unified.Theory09.Cost
import SheTheorem.WalshBracket

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

def noise (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0)
    (f : ℝ → ℝ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  if r = 0 then 0 else stoppedProcess (residual μ X f) σ r ω

def bracket (u : Paths.Field Ω) (γ : ℝ) (σ : Ω → WithTop ℝ≥0)
    (f : ℝ → ℝ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  2 * realEnergy (stopField σ (testField u γ f)) r ω

omit m in
theorem energy_bound {n : ℕ} (hle : σ ≤ energyStop (rootRate u (2*γ)) n)
    {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (r : ℝ≥0) (ω : Ω) :
    pathEnergy (stopField σ (testField u γ f)) r ω ≤ ENNReal.ofReal (B^2) * n := by
  have hr : (endTime σ r ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (2*γ)) n ω := by
    unfold endTime
    rw [WithTop.untopA_eq_untop (ne_of_lt ((min_le_left ..).trans_lt (WithTop.coe_lt_top _))),
      WithTop.coe_untop]
    exact (min_le_right ..).trans (hle ω)
  rw [pathEnergy_stopField]
  change pathEnergy (testField u γ f) (endTime σ r ω) ω ≤ _
  refine le_trans ?_ (mul_le_mul_right (pathEnergy_le ω hr) (ENNReal.ofReal (B^2)))
  rw [pathEnergy,pathEnergy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro s
  dsimp only [spatialEnergy]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  simp only [testField,Gaussian.integrand,rootRate,show 2*γ/2 = γ by ring,
    Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sq_le_sq.mpr
    ((show |f y| ≤ B from hB y).trans (le_abs_self B)))) _

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem noise_eq (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) :
    ∀ᵐ ω ∂P, ∀ r, noise μ X σ f r ω = stoppedProcess (residual μ X f) σ r ω := by
  filter_upwards [H.initial] with ω hω r
  by_cases h : r = 0
  · subst r
    rw [noise,ite_eq_left rfl,stoppedProcess_eq_of_le
      (show ((0:ℝ≥0):WithTop ℝ≥0) ≤ σ ω from bot_le)]
    simp [Theory09.residual,hω]
  · exact ite_eq_right h

omit m in
theorem drift_regular {t : ℝ≥0} (ht : ∀ ω, σ ω ≤ t) {C : ℝ} (hc : 0 ≤ C) (ω : Ω)
    (h : ∀ l r : ℝ, 0 ≤ l → l ≤ r →
      |driftAt X σ f r ω - driftAt X σ f l ω| ≤ C*(r-l)) :
    Continuous (fun r : ℝ≥0 => driftAt X σ f r ω) ∧
    ∀ r : ℝ≥0, |driftAt X σ f r ω| ≤ C*t := by
  have he (l r : ℝ≥0) (hlr : l ≤ r) :
      dist (driftAt X σ f l ω) (driftAt X σ f r ω) ≤ C * dist l r := by
    rw [dist_comm,Real.dist_eq,dist_comm l,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlr))]
    exact h _ _ (NNReal.coe_nonneg l) hlr
  constructor
  · apply LipschitzWith.continuous (K := ⟨C,hc⟩)
    apply LipschitzWith.of_dist_le_mul
    intro l r
    rcases le_total l r with hl|hr
    · exact he l r hl
    · rw [dist_comm,dist_comm l]; exact he r l hr
  intro r
  have hz : driftAt X σ f 0 ω = 0 := by
    rw [driftAt_eq ht ω le_rfl,Theory09.primitive,min_eq_left (NNReal.coe_nonneg _)]
    simp
  have h' := h 0 (min (r:ℝ) t) le_rfl (le_min (NNReal.coe_nonneg r) (NNReal.coe_nonneg t))
  rw [hz,sub_zero,sub_zero] at h'
  have hh : driftAt X σ f (min (r:ℝ) t) ω = driftAt X σ f r ω := by
    rw [driftAt_eq (r := min (r:ℝ) t) ht ω (le_min (NNReal.coe_nonneg r) (NNReal.coe_nonneg t)),driftAt_eq ht ω (NNReal.coe_nonneg r),
      Theory09.primitive,Theory09.primitive,min_assoc,min_eq_right (NNReal.coe_le_coe.mpr (endTime_le σ t ω))]
  rw [hh] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hc)

theorem bounded (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a (2*γ) n T t
    ∃ C, Bounded (noise μ X σ f) (bracket u γ σ f) F P C := by
  intro σ
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have hle : σ ≤ energyStop (rootRate u (2*γ)) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  let hp := (test_pred S.paths.predictable γ hf).stopField hσ
  let hi := test_mem (P := P) S.paths.predictable hσ hle hf
  have hfin : ENNReal.ofReal (B^2) * n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n)
  have hl : LocallySquareIntegrable P (stopField σ (testField u γ f)) :=
    fun r => Eventually.of_forall fun ω => ne_top_of_le_ne_top hfin (energy_bound hle hB r ω)
  obtain ⟨D,hD,hd⟩ := read_paths S.paths a (2*γ) n T t hf
  obtain ⟨A,hA,hb⟩ := drift_paths S.paths a (2*γ) n T t hf
  have hm := (coord_data S ha n T t hf).1
  have he := noise_eq S.paths σ f
  have hx : Martingale (noise μ X σ f) F P := by
    apply hm.congr
    · intro r
      by_cases hz : r = 0
      · unfold noise; simp only [hz,ite_true]; exact stronglyMeasurable_const
      · unfold noise; simp only [hz,ite_false]; exact hm.1 r
    · intro r
      filter_upwards [he] with ω hw using (hw r).symm
  refine ⟨max (D + (|Gaussian.pair μ f| + A*t)) (2 * (ENNReal.ofReal (B^2) * n).toReal),
    hx,?_,by ext; simp [noise],by ext; simp [bracket],by positivity,?_⟩
  · apply ((integralProcess_compensated_martingale W hp hi).smul (2:ℝ)).congr
    · intro r
      exact (((hx.1 r).measurable.pow_const 2).sub
        (measurable_const.mul (hp.measurable_realEnergy r))).stronglyMeasurable
    intro r
    filter_upwards [he,test_residual S hσ hle hf r,integralProcess_ae W hp hi r] with ω e d g
    change 2 * (integralProcess W hp hi r ω ^ 2 - realEnergy _ r ω) =
      noise μ X σ f r ω ^ 2 - 2 * realEnergy (stopField σ (testField u γ f)) r ω
    rw [e,d,g,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  filter_upwards [hd,hb,he,realEnergy_regular hp hl] with ω hy ha' e q
  obtain ⟨hc,hb'⟩ := drift_regular ht hA ω ha'.2.2
  have eq (r : ℝ≥0) : noise μ X σ f r ω = readAt X σ f r ω -
      (Gaussian.pair μ f + driftAt X σ f r ω) := by
    rw [e,split_read μ,Real.toNNReal_coe,add_sub_cancel_left]
  refine ⟨?_, continuous_const.mul q.2.2, fun l r h => mul_le_mul_of_nonneg_left
    (q.2.1 h) (by norm_num),fun r => ⟨?_,?_⟩⟩
  · simp only [eq]
    exact (hy.1.comp NNReal.continuous_coe).sub (continuous_const.add hc)
  · rw [eq]
    exact ((abs_sub ..).trans (add_le_add (hy.2 _) ((abs_add_le ..).trans
      (add_le_add le_rfl (hb' r))))).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    rw [bracket,realEnergy,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (energy_bound hle hB r ω))
      (by norm_num)

end Unified.NG
