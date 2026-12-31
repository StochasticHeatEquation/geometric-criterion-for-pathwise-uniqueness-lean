import Unified.Local18.PoleClock

/-! For an α-stable driver the quantity controlled here is the
first moment of the α-clock, not the square energy. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified.Gaussian Unified.Regular Unified.Shift Unified.Mild Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {b : Stable.Index} {N : Stable.MarkedPRM b P F} {γ : ℝ}
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem jump_pole_clock (h : Stable.LocalSolution N γ μ X u) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    (∫⁻ ω, Tail.clock b.val 0 1 (poleField γ u ε x) ω ∂P) < ∞ := by
  have h' := (jump_start_iff.mp h).2
  have hg := h'.1.admissible
  have pb := zero_lt_one.trans b.property.1
  have pg := (div_pos zero_lt_one pb).trans_le hg.1
  obtain ⟨_,q,H,hq,hjq,hqa,hH,hH',_⟩ := stable_exponents b hg
  obtain ⟨r,hqr,hra⟩ := exists_between hqa
  have hj : 1 ≤ b.val * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ pb).mp hg.1
  obtain ⟨C,hC,hc⟩ := jump_cond_estimates.{v} (H := H) 1 hg (hq.trans hqr.le) hra
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass:ℝ)
  obtain ⟨Z,hZ,hz⟩ := uniform_costs (D := 1) zero_lt_one b.property.1 b.property.2.le hj
    ((hjq.trans hqa.le).trans b.property.2.le) (hjq.trans_lt hqr) hH hH' hC L
  obtain ⟨τ,ht,_,fin,cov⟩ := event_stops h'.1.paths.predictable
    h'.1.paths.initial_measurable (zero_le_one.trans hj) h'.1.global_clock
    (B := univ) MeasurableSet.univ (by simp) 1
  rw [cond_univ] at fin cov
  have hf := MildKernel.good_onTime (T := 1) (r := 1+ε)
    (by simpa only [NNReal.coe_one] using lt_add_of_pos_right 1 he.1) x
  have bound (n : ℕ) :
      (∫⁻ ω, Tail.clock b.val 0 1 (stopField (τ n) (poleField γ u ε x)) ω ^ (1:ℝ) ∂P) ≤ Z := by
    have hv : ValueBound P (τ n) (fun _ => μ) X u 1 b.val (b.val*γ) r C := by
      simpa only [cond_univ] using
        (hc h'.1 (B := univ) MeasurableSet.univ (by simp) (ht n) (by simp)).1
    have cost := (hz h'.1.paths h'.2 Measure.AbsolutelyContinuous.rfl
      (ae_of_all _ fun _ => hL.le) (fin n) (ht n) hv).1 ε he x
    simp only [ENNReal.rpow_one,poleField]
    rw [stopped_clock_mean h.paths.predictable (ht n) pg.le pb hf.1]
    simpa only [smoothWeight,div_one,NNReal.coe_one] using cost
  have limit := clock_unstop (predictable_integrand h.paths.predictable γ hf.1) ht cov bound
  simpa only [poleField,ENNReal.rpow_one] using limit.trans_lt hZ

end Unified.Local18
