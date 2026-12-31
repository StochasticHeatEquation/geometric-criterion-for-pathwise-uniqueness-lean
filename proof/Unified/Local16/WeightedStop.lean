import Unified.Local16.WeightedClock
import Unified.LipEnergy

/-! Original filtration, energy of w v. The stopping argument follows
Local17.BackwardStop (28ed28258) with the actual horizon T. The unweighted
a.s. L² estimate used to remove stops is Conv.stable_l2 under P. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Conv
  Unified.Stable Unified.Couple.Lip
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} (c : Control a) {D : ℝ} {T : ℝ≥0}
  {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}

def dampedField (D : ℝ) (u : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  Weighted.w D (s,y) * (c.decay s * (u s ω y : ℝ))

theorem damped_pred (D : ℝ) (hu : Paths.PredictableField F.predictable u) :
    PredictableField F (c.dampedField D u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have he : Measurable c.decay := by unfold decay; fun_prop
  exact ((Weighted.measurable_w D).comp ((NNReal.continuous_coe.measurable.comp
    ht).prodMk measurable_snd)).mul ((he.comp ht).mul (NNReal.continuous_coe.measurable.comp hu))

omit m in
theorem damped_nonneg (D : ℝ) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :
    0 ≤ slice (c.dampedField D u) ω p :=
  mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (c.decay_pos _).le (NNReal.coe_nonneg _))

theorem weighted_energy (D : ℝ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (ω : Ω) :
    Weighted.l2 T (c.weightedField D u ω) = pathEnergy (c.dampedField D u) T ω ^ (1/2:ℝ) := by
  have hm := c.weightedField_meas D hu ω
  rw [Weighted.l2,Weighted.strip,lintegral_prod _ (hm.pow_const (2:ℝ)).aemeasurable,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,pathEnergy]
  apply congrArg (fun x : ℝ≥0∞ => x ^ (1/2:ℝ))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply lintegral_congr
  intro y
  have he : c.weightedField D u ω (t,y) = ‖c.dampedField D u t.toNNReal ω y‖ₑ := by
    have hn : 0 ≤ c.dampedField D u t.toNNReal ω y := c.damped_nonneg D u ω (t,y)
    rw [Real.eNorm_of_nonneg hn]
    simp only [weightedField,dampedField,Real.coe_toNNReal _ ht.1.le]
  rw [he,ENNReal.rpow_ofNat,eNorm_pow]

def levelTime (D : ℝ) (u : Paths.Field Ω) (n : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (energyStop (c.dampedField D u) n ω) (T : WithTop ℝ≥0)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..))

omit m in
theorem levelTime_coe (D : ℝ) (u : Paths.Field Ω) (n : ℕ) (T : ℝ≥0) (ω : Ω) :
    (c.levelTime D u n T ω : WithTop ℝ≥0) =
      min (energyStop (c.dampedField D u) n ω) (T : WithTop ℝ≥0) :=
  WithTop.coe_untop _ _

omit m in
theorem levelTime_le (D : ℝ) (u : Paths.Field Ω) (n : ℕ) (T : ℝ≥0) (ω : Ω) :
    c.levelTime D u n T ω ≤ T := by
  rw [← WithTop.coe_le_coe,levelTime_coe]
  exact min_le_right ..

theorem levelTime_stop [F.IsRightContinuous] (D : ℝ) (hu : Paths.PredictableField F.predictable u)
    (n : ℕ) (T : ℝ≥0) : IsStoppingTime F (fun ω => (c.levelTime D u n T ω : WithTop ℝ≥0)) := by
  simp_rw [levelTime_coe]
  exact ((c.damped_pred D hu).isStoppingTime_energyStop n).min_const _

theorem level_L2 (D : ℝ) (hu : Paths.PredictableField F.predictable u)
    (n : ℕ) (T : ℝ≥0) (ω : Ω) :
    Weighted.l2 (c.levelTime D u n T ω) (c.weightedField D u ω) ≤ (n:ℝ≥0∞)^(1/2:ℝ) := by
  rw [c.weighted_energy D hu]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  let H := c.dampedField D u
  let r := c.levelTime D u n T ω
  have h : (r : WithTop ℝ≥0) ≤ energyStop H n ω := by
    unfold r
    rw [c.levelTime_coe]
    exact min_le_left ..
  refine le_trans ?_ (energy_bound H n r ω)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have e := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans h
  simp only [spatialEnergy,stopField,ite_eq_left (And.intro (Real.toNNReal_pos.mpr ht.1) e),H]

theorem level_clock (hD : 4 ≤ D) (hT : (T:ℝ) < 1)
    (hu : Paths.PredictableField F.predictable u) (n : ℕ) (ω : Ω) :
    let j := a.val * c.γ
    Tail.clock a.val 0 (c.levelTime D u n T ω) (c.weightedInput hD hT u) ω ≤
      ENNReal.ofReal (Weighted.C^a.val) *
        ((n:ℝ≥0∞)^((1/2:ℝ)*j) * Weighted.holderC D a.val j) := by
  intro j
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 < j := mul_pos ha ((one_div_pos.mpr ha).trans_le c.admissible.1)
  apply (c.weighted_clock hD hT (c.levelTime_le D u n T ω) hu ω).trans
  rw [ENNReal.rpow_mul (n:ℝ≥0∞)]
  exact mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow
    (c.level_L2 D hu n T ω) hj.le) _) _

theorem level_exhaust {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous]
    [F.IsComplete P] {N : MarkedPRM a P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (h : LocalSolution N c.γ μ X u) (hD : 4 ≤ D) (hT : (T:ℝ) < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, c.levelTime D u n T ω = T := by
  have hp := c.damped_pred D h.paths.predictable
  filter_upwards [Conv.stable_l2 h] with ω hw
  have he : MemLp (slice (c.dampedField D u) ω) 2 (Clock.spaceTime T) := by
    apply ((hw T).const_mul (Real.sqrt (2*Real.pi))⁻¹).mono'
      (slice_meas (show Tail.Pred F (c.dampedField D u) from hp) ω).aestronglyMeasurable
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hmem
    have ht : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := hmem
    have hh : 1 ≤ D/2-p.1 := by linarith [ht.2]
    have hl : 0 < D/2-p.1 := by linarith
    have hb : heatKernel (D/2-p.1) p.2 ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
      apply (heatKernel_le_at_zero hl p.2).trans
      simp only [heatKernel,ite_eq_left hl,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
        Real.exp_zero,mul_one]
      exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
        (le_mul_of_one_le_right (by positivity) hh))
    rw [Real.norm_of_nonneg (c.damped_nonneg D u ω p)]
    simp only [slice,dampedField,Weighted.w,Real.coe_toNNReal _ ht.1.le]
    exact mul_le_mul hb (mul_le_of_le_one_left (NNReal.coe_nonneg _) (c.decay_le _))
      (mul_nonneg (c.decay_pos _).le (NNReal.coe_nonneg _)) (by positivity)
  have hz := he.eLpNorm_lt_top
  rw [norm_energy hp] at hz
  have hf : pathEnergy (c.dampedField D u) T ω ≠ ∞ := by
    intro hh
    rw [hh,ENNReal.top_rpow_of_pos (by norm_num)] at hz
    exact lt_irrefl _ hz
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop k] with n hn
  have hs : (T : WithTop ℝ≥0) ≤ energyStop (c.dampedField D u) n ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hk.not_ge ((Nat.cast_le.mpr hn).trans (hl.le.trans (pathEnergy_mono _ _ hst.le)))
  exact WithTop.coe_eq_coe.mp ((c.levelTime_coe D u n T ω).trans (min_eq_right hs))

end Unified.Local16.Control
