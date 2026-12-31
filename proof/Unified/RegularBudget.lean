import Unified.ClockStop
import Unified.RegularJumpClock
import Unified.RenewRestart

/-! Initial mass and accumulated power cutoffs for random starts. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

theorem moment_measurable [SFinite P] (hu : Paths.PredictableField F.predictable u)
    (hτ : IsStoppingTime F τ) (j : ℝ) : Measurable (moment P τ u j) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hv : Measurable (fun p : (ℝ × ℝ) × Ω => u p.1.1.toNNReal p.2 p.1.2) :=
    hm.comp (((measurable_real_toNNReal.comp measurable_fst.fst).prodMk
      measurable_snd).prodMk measurable_fst.snd)
  have hs : MeasurableSet {p : (ℝ × ℝ) × Ω | (p.1.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2} :=
    measurableSet_le (WithTop.measurable_coe.comp (measurable_real_toNNReal.comp
      measurable_fst.fst)) ((hτ.measurable.mono hτ.measurableSpace_le le_rfl).comp measurable_snd)
  convert ((hv.coe_nnreal_ennreal.pow_const j).indicator hs).lintegral_prod_right' (ν := P) using 1
  funext p
  exact (lintegral_indicator (μ := P) (f := fun ω => power u j ω p) (F.le _ _ (hτ.measurableSet_ge p.1.toNNReal))).symm

def limitStop (ξ : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω) (j : ℝ) (n : ℕ)
    (ω : Ω) : WithTop ℝ≥0 :=
  if ((ξ ω).mass : ℝ) ≤ n then energyStop (integrand (j/2) u 1) n ω else 0

theorem limitStop_time [F.IsRightContinuous] (hξ : Measurable[F 0] ξ)
    (hu : Paths.PredictableField F.predictable u) (j : ℝ) (n : ℕ) :
    IsStoppingTime F (limitStop ξ u j n) := by
  intro t
  have he : {ω | limitStop ξ u j n ω ≤ t} = {ω | ((ξ ω).mass : ℝ) ≤ n}ᶜ ∪
      {ω | energyStop (integrand (j/2) u 1) n ω ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff,limitStop]
    split_ifs with h <;> simp [h]
    exact WithTop.coe_le_coe.mpr bot_le
  rw [he]
  exact (F.mono (show 0 ≤ t from bot_le) _
      (measurableSet_le (measurable_mass.comp hξ)
        measurable_const)).compl.union
    ((predictable_integrand hu _ Solution.goodOne.1).isStoppingTime_energyStop n t)

omit m in
theorem initial_le {n : ℕ} {T : ℝ≥0} (ht : 0 < T) {ω : Ω}
    (hw : (T : WithTop ℝ≥0) ≤ limitStop ξ u j n ω) : ((ξ ω).mass : ℝ) ≤ n := by
  have h : ((ξ ω).mass : ℝ) ≤ n := by
    by_contra hn
    rw [limitStop,ite_eq_right hn] at hw
    exact (WithTop.coe_lt_coe.mpr ht).not_ge hw
  exact h

omit m in
theorem base_eq (hj : 0 ≤ j) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖integrand (j/2) u 1 t ω y ^ 2‖ₑ = (u t ω y : ℝ≥0∞) ^ j := by
  rw [integrand, Pi.one_apply, one_mul, Real.eNorm_of_nonneg (sq_nonneg _), ← Real.rpow_two,
    ← Real.rpow_mul (NNReal.coe_nonneg _), div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hj, ENNReal.ofReal_coe_nnreal]

theorem limitStop_cover (hu : Paths.PredictableField F.predictable u)
    (hj : 0 ≤ j) (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u j ω p ∂spaceTime T) < ∞)
    (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) ≤ limitStop ξ u j n ω := by
  filter_upwards [hc] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_gt ((ξ ω).mass : ℝ)
  obtain ⟨l,hl⟩ := ENNReal.exists_nat_gt (hw T).ne
  refine ⟨max k l,?_⟩
  rw [limitStop,ite_eq_left (hk.le.trans (Nat.cast_le.mpr (le_max_left _ _))),
    ← not_lt,energyStop_lt_iff]
  rintro ⟨s,hs,h⟩
  apply h.not_ge
  refine (pathEnergy_mono _ ω hs.le).trans ?_
  rw [spaceTime,lintegral_prod _ (measurable_power hu _ ω).aemeasurable] at hl
  simp only [pathEnergy,spatialEnergy,base_eq hj]
  exact hl.le.trans (Nat.cast_le.mpr (le_max_right _ _))

def source (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω) (j : ℝ) (D : ℝ≥0) :=
  (Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ)).indicator (moment P τ u j)

theorem source_measurable [SFinite P] (hu : Paths.PredictableField F.predictable u)
    (hτ : IsStoppingTime F τ) (j : ℝ) (D : ℝ≥0) : Measurable (source P τ u j D) :=
  (moment_measurable hu hτ j).indicator (measurableSet_Ioc.preimage measurable_fst)

theorem limitStop_bound [IsProbabilityMeasure P] (hu : Paths.PredictableField F.predictable u)
    (hj : 0 ≤ j) {n : ℕ} (hτ : IsStoppingTime F (limitStop ξ u j n)) (D : ℝ≥0) :
    (∫⁻ p, source P (limitStop ξ u j n) u j D p) ≤ n := by
  have he := stopped_clock_mean (P:=P) hu hτ (show 0 ≤ j/2 by positivity)
    (show 0 < (2:ℝ) by norm_num) Solution.goodOne.1 D
  simp only [Pi.one_apply,abs_one,ENNReal.ofReal_one,ENNReal.one_rpow,one_mul,
    show 2 * (j/2) = j by ring] at he
  rw [source,lintegral_indicator (measurableSet_Ioc.preimage measurable_fst),← Conv.spaceTime_eq,
    ← he]
  refine (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) ?_).trans_eq (by simp)
  intro ω
  refine le_trans ?_ (stopped_pathEnergy_le (integrand (j/2) u 1) n ω)
  simp only [Tail.clock,NNReal.coe_zero,ENNReal.rpow_two]
  refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply lintegral_mono
  intro y
  simp only [zeroExtendField,ite_eq_left hs.1.le,stopField,limitStop,
    Real.toNNReal_pos.mpr hs.1,true_and]
  split_ifs with h h' h'' <;> simp
  exact False.elim ((WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hs.1)).not_ge h'')

end Unified.Regular
