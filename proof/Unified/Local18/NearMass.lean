import Unified.Local18.NearWeight

/-! Bound the total tilted sampling measure by the integrated full heat
reading. Tonelli is used in the order (s,y), then ω, so no joint
measurability of the unsmoothed restricted past integral is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def nearLaw (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :=
  (nearBase (P.restrict (lives X a b R d j C g n)) n).withDensity (nearWeight X a b R d j C g n)

def weightMeas (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :=
  AEMeasurable (nearWeight X a b R d j C g n) (nearBase (P.restrict (lives X a b R d j C g n)) n)

omit [IsProbabilityMeasure P] in
theorem near_support {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ}
    (mw : weightMeas P X a b R d j C g n) :
    ∀ᵐ z ∂nearLaw P X a b R d j C g n, localHeat X a b R n z ∈ Ioc 0 (barrier d j C n) := by
  refine (ae_withDensity_iff' mw).mpr (ae_of_all _ fun z hz => ?_)
  unfold nearWeight at hz
  split_ifs at hz with h
  · exact h.2.2
  exact False.elim (hz rfl)

omit [IsProbabilityMeasure P] in
theorem near_field_nonneg {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ}
    (mw : weightMeas P X a b R d j C g n) (hr : 4 ≤ R) (u : Paths.Field Ω) :
    0 ≤ᵐ[nearLaw P X a b R d j C g n] nearField X u a b R n := by
  filter_upwards [near_support mw] with z hz
  exact div_nonneg (mul_nonneg (nearLength_pos hr).le (NNReal.coe_nonneg _)) hz.1.le

theorem near_charge_at (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    (a b d j C : ℝ) {R : ℝ} (hr : 4 ≤ R) (g : HeatGrid) (n : ℕ) (s : ℝ) (y : ℝ) :
    (∫⁻ ω in lives X a b R d j C g n, nearWeight X a b R d j C g n (ω,s,y) ∂P) ≤
      (nearWindow a b R n).indicator
        (fun _ => ENNReal.ofReal (fullSlice P X a b R d j C g n s / nearLength R)) y := by
  have hp := nearLength_pos hr
  by_cases hy : y ∈ nearWindow a b R n
  · rw [indicator_of_mem hy]
    have hm := F.le _ _ (cut_meas ad a b R d j C g n s.toNNReal)
    have i := (window_martingale p ad init fixed a b R n
      (show MeasurableSet[F (stepIndex n 0)] univ from MeasurableSet.univ)).integrable s.toNNReal
    rw [Measure.restrict_univ] at i
    have hi := (i.integrableOn (s := cut X a b R d j C g n s.toNNReal)).div_const (nearLength R)
    have nn : 0 ≤ᵐ[P.restrict (cut X a b R d j C g n s.toNNReal)]
        fun ω => backwardWindow X a b R n s.toNNReal ω / nearLength R := by
      filter_upwards with ω
      apply div_nonneg _ hp.le
      unfold backwardWindow
      split_ifs
      · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
      exact measureReal_nonneg
    rw [fullSlice,← integral_div,ofReal_integral_eq_lintegral_ofReal hi nn,← lintegral_indicator hm]
    refine lintegral_mono' Measure.restrict_le_self ?_
    intro ω
    dsimp only [nearWeight]
    split_ifs with h
    · rw [indicator_of_mem h.1]
      exact le_rfl
    exact bot_le
  simp [nearWeight,hy]

theorem near_mass (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ} (hr : 4 ≤ R) (hab : b-a = 1)
    (mw : weightMeas P X a b R d j C g n)
    (hz : IntegrableOn (fullSlice P X a b R d j C g n) (Ioc 0 (stepTime n / 2))) :
    nearLaw P X a b R d j C g n univ ≤
      ENNReal.ofReal (∫ s in Ioc 0 (stepTime n / 2), fullSlice P X a b R d j C g n s) := by
  have hp := nearLength_pos hr
  have nn (s) : 0 ≤ fullSlice P X a b R d j C g n s := by
    apply integral_nonneg
    intro ω
    unfold backwardWindow
    split_ifs
    · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
    exact measureReal_nonneg
  rw [nearLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ nn),nearBase,
    lintegral_prod_symm _ mw]
  refine (lintegral_prod_le _).trans (lintegral_mono fun s => ?_)
  refine (lintegral_mono (near_charge_at p ad init fixed a b d j C hr g n s)).trans ?_
  have hG : MeasurableSet (nearWindow a b R n) := measurableSet_Ioo
  have hf : volume (nearWindow a b R n) ≠ ∞ := measure_Ioo_lt_top.ne
  rw [lintegral_indicator hG,setLIntegral_const,← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_mul (div_nonneg (nn s) hp.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (mul_le_mul_of_nonneg_left (nearLength_bound hr hab n) (div_nonneg (nn s) hp.le)).trans_eq
    (div_mul_cancel₀ _ hp.ne')

end Unified.Local18
