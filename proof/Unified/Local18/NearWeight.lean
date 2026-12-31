import Unified.Local18.NearFloor
import Unified.Local18.FieldCosts

/-! Explicit near weight H/L and field Ly/H. The indicator can include
the entire past cut. Outside that cut the weighted integrand is zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def nearBase (Q : Measure Ω) (n : ℕ) : Measure (Ω × ℝ × ℝ) :=
  Q.prod ((volume.restrict (Ioc 0 (stepTime n / 2))).prod volume)

def nearWeight (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ)
    (z : Ω × ℝ × ℝ) : ℝ≥0∞ := by
  classical
  exact if z.1 ∈ cut X a b R d j C g n z.2.1.toNNReal ∧ z.2.2 ∈ nearWindow a b R n ∧
      localHeat X a b R n z ∈ Ioc 0 (barrier d j C n)
    then ENNReal.ofReal (localHeat X a b R n z / nearLength R) else 0

def nearField (X : Paths.Process Ω) (u : Paths.Field Ω) (a b R : ℝ) (n : ℕ)
    (z : Ω × ℝ × ℝ) : ℝ :=
  nearLength R * (u (1-stepTime n+z.2.1).toNNReal z.1 z.2.2 : ℝ) / localHeat X a b R n z

omit m in
theorem near_drift_point (X : Paths.Process Ω) (u : Paths.Field Ω)
    {a b R d j C l : ℝ} {g : HeatGrid} {n : ℕ} (hr : 4 ≤ R) (hd : 0 < d) (hj : 1 ≤ j)
    (ω : Ω) {s : ℝ} (hs : s ∈ Ioc 0 (stepTime n / 2)) (y : ℝ) :
    nearWeight X a b R d j C g n (ω,s,y) *
        ENNReal.ofReal (tilted (localHeat X a b R n) (nearField X u a b R n) j l (ω,s,y)) ≤
      ENNReal.ofReal (nearPrice R (d+j) j) *
        (ENNReal.ofReal (Real.exp (-(l*backwardWindow X a b R n s.toNNReal ω))) *
          (ENNReal.ofReal (windowHeat (heatWindow a b R n) (stepTime n-s) y)^(d+j) *
            (u (1-stepTime n+s).toNNReal ω y : ℝ≥0∞)^j)) := by
  have pj := zero_lt_one.trans_le hj
  have pa := add_pos hd pj
  have pl := nearLength_pos hr
  have pf := floorHeat_pos
  have pc : 0 ≤ nearPrice R (d+j) j := by unfold nearPrice; positivity
  have pw : 0 ≤ windowHeat (heatWindow a b R n) (stepTime n-s) y :=
    integral_nonneg fun _ => heatKernel_nonneg _ _
  unfold nearWeight
  split_ifs with h
  · have ph := h.2.2.1
    have pv := (u (1-stepTime n+s).toNNReal ω y).coe_nonneg
    have e := near_clock_point (a := a) (b := b) (l := l) (j := j) hr pa.le
      (show 0 < stepTime n - s by linarith [hs.1,hs.2])
      (sub_le_self _ hs.1.le) h.2.1 ph pv
    rw [mul_comm,← ENNReal.ofReal_mul' (div_nonneg ph.le pl.le),
      ENNReal.ofReal_rpow_of_nonneg pw pa.le,← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg pv pj.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg pw (d+j)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul pc]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using (show
      tilted (localHeat X a b R n) (nearField X u a b R n) j l (ω,s,y) *
        (localHeat X a b R n (ω,s,y) / nearLength R) ≤
        nearPrice R (d+j) j * (Real.exp (-(l*backwardWindow X a b R n s.toNNReal ω)) *
          windowHeat (heatWindow a b R n) (stepTime n-s) y ^ (d+j) *
          (u (1-stepTime n+s).toNNReal ω y : ℝ)^j) from e)
  simp

theorem near_drift (Q : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    {a b R d j C l : ℝ} {g : HeatGrid} {n : ℕ} (hr : 4 ≤ R) (hd : 0 < d) (hj : 1 ≤ j)
    (mw : AEMeasurable (nearWeight X a b R d j C g n) (nearBase Q n))
    (mf : AEStronglyMeasurable (tilted (localHeat X a b R n) (nearField X u a b R n) j l)
      ((nearBase Q n).withDensity (nearWeight X a b R d j C g n))) :
    (∫⁻ z, ENNReal.ofReal (tilted (localHeat X a b R n) (nearField X u a b R n) j l z)
      ∂(nearBase Q n).withDensity (nearWeight X a b R d j C g n)) ≤
      ENNReal.ofReal (nearPrice R (d+j) j) *
        ∫⁻ ω, windowDrift X u a b R (d+j) j n l (stepTime n / 2).toNNReal ω ∂Q := by
  rw [lintegral_withDensity_eq_lintegral_mul₀' mw mf.aemeasurable.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,nearBase]
  refine (lintegral_prod_le _).trans (lintegral_mono fun ω => ?_)
  rw [windowDrift,Real.coe_toNNReal _ (half_pos (stepTime_pos n)).le,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_prod_le _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => near_drift_point X u hr hd hj ω hs y

end Unified.Local18
