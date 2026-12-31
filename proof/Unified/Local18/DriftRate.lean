import Unified.Local18.TiltRate

/-! At physical time 1-r+s the unscaled rate is exactly the original
spatial window cost. The translation preserves Lebesgue time including
the closed right endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def startAt (n : ℕ) : ℝ≥0 := (1-stepTime n).toNNReal

theorem start_real (n : ℕ) : (startAt n:ℝ) = 1-stepTime n :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (stepTime_le n))

theorem start_index (n : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n/2) :
    stepIndex n s = startAt n+s := by
  rw [← NNReal.coe_inj,(index_early n hs).1,NNReal.coe_add,start_real]

theorem start_zero (n : ℕ) : stepIndex n 0 = startAt n := by
  rw [start_index n (show ((0:ℝ≥0):ℝ) ≤ stepTime n / 2 from (half_pos (stepTime_pos n)).le),
    add_zero]

theorem translation (b : ℝ) (s : ℝ≥0) :
    MeasurePreserving (fun v : ℝ => b+v) (times s) (volume.restrict (Ioc b (b+s))) := by
  have hm : MeasurePreserving (fun v : ℝ => b+v) volume volume :=
    measurePreserving_add_left _ _
  have he : (fun v : ℝ => b+v) ⁻¹' Ioc b (b+s) = Ioc (0:ℝ) (s:ℝ) := by
    ext v
    simp
  rw [times,← he]
  exact hm.restrict_preimage measurableSet_Ioc

def rateSpace (u : Paths.Field Ω) (p : Parameters) (f : Probe) (r v : ℝ) (ω : Ω) (y : ℝ) :=
  (f.flow (r-(v.toNNReal:ℝ))).f y ^ p.a * (u v.toNNReal ω y : ℝ)^p.j

def stepDensity (X : Paths.Process Ω) (u : Paths.Field Ω) (a b R α j : ℝ)
    (n : ℕ) (l s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(l * backwardWindow X a b R n s.toNNReal ω))) *
    ∫⁻ y : ℝ, ENNReal.ofReal (windowHeat (heatWindow a b R n) (stepTime n - s) y) ^ α *
      (u (1-stepTime n+s).toNNReal ω y : ℝ≥0∞) ^ j

omit m in
theorem rate_at_cut (X : Paths.Process Ω) (u : Paths.Field Ω) (p : Parameters)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {s : ℝ} (hs : s ∈ Ioc 0 (stepTime n/2)) (ω : Ω)
    (hi : Integrable (rateSpace u p (testWindow a b R n hl) (windowPole n) (1-stepTime n+s) ω)) :
    ENNReal.ofReal (obsRate X u p.a p.j (testWindow a b R n hl) (windowPole n)
      (1-stepTime n+s) ω) =
      ENNReal.ofReal (l^p.a) * stepDensity X u a b R p.a p.j n l s ω := by
  let w := 1-stepTime n+s
  have hw := add_nonneg (sub_nonneg.mpr (stepTime_le n)) hs.1.le
  have hs' : (s.toNNReal:ℝ) ≤ stepTime n/2 := by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2
  have eq : stepIndex n s.toNNReal = w.toNNReal := by
    rw [start_index n hs',← NNReal.coe_inj,NNReal.coe_add,start_real,Real.coe_toNNReal _ hs.1.le,
      Real.coe_toNNReal _ hw]
  have e := test_window X a b R n hl hs' ω
  have ht := pole_cut n hs'
  rw [eq,Real.coe_toNNReal _ hw] at e ht
  have nn : 0 ≤ᵐ[volume] rateSpace u p (testWindow a b R n hl) (windowPole n) w ω :=
    ae_of_all _ fun y => mul_nonneg (Real.rpow_nonneg ((Probe.flow _ _).pos y) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  rw [obsRate,e,ENNReal.ofReal_mul (Real.exp_pos _).le,stepDensity,
    mul_left_comm (ENNReal.ofReal (l^p.a))]
  congr 1
  change ENNReal.ofReal (∫ y, rateSpace u p (testWindow a b R n hl) (windowPole n) w ω y) = _
  rw [ofReal_integral_eq_lintegral_ofReal hi nn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  have hn : 0 ≤ windowHeat (heatWindow a b R n) (stepTime n-s) y :=
    integral_nonneg fun _ => heatKernel_nonneg _ _
  unfold rateSpace
  rw [Real.coe_toNNReal _ hw,flow_window _ _ _ _ _ ht,
    show 1-(1-stepTime n+s) = stepTime n-s by ring,
    Real.mul_rpow hl.le hn,ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hl.le _)
      (Real.rpow_nonneg hn _)),ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _),
    ← ENNReal.ofReal_rpow_of_nonneg hn (zero_le_one.trans p.ha),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans p.hj),
    ENNReal.ofReal_coe_nnreal,mul_assoc]

end Unified.Local18
