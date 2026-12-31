import Unified.Local18.DriverZero
import Unified.Local17.FocusedMany
import Unified.Theory11.OuterHit

/-! Identify the canonical unit hit and the weight on the entire space of
finite measures. No regularity event is needed for these identifications. -/
noncomputable section
open Unified MeasureTheory Set Filter SheTheorem ProbabilityTheory
open Unified.Local17 Unified.Local17.Physical Unified.Theory14.StrictVisits
open scoped ENNReal NNReal ENat
namespace Unified.Theory11.SpectralCover

universe v

theorem driver_unit_event : Local18.unitEvent = unitBoundary := by
  ext μ
  have he : {x | (Shift.recoveredProfile μ x : ℝ) = 0} =
      {x | 0 < Resolve.value μ x}ᶜ := by
    ext x
    change (Shift.recoveredProfile μ x : ℝ) = 0 ↔ ¬ 0 < (Shift.recoveredProfile μ x : ℝ)
    rw [not_lt]
    exact ⟨fun h => h.le, fun h => le_antisymm h (NNReal.coe_nonneg _)⟩
  change (frontier {x | (Shift.recoveredProfile μ x : ℝ) = 0} ∩
    Ioo ((0 : ℝ) - 1) (0 + 1)).Nonempty ↔ (lateBoundary μ ∩ Ioo (-1) 1).Nonempty
  rw [he, frontier_compl, zero_sub, zero_add, lateBoundary]

theorem driver_unit_many : unitMany 1 = unitBoundary := by
  ext μ
  change ((1 : ℕ) : ℕ∞) ≤ (lateBoundary μ ∩ Ioo (-1) 1).encard ↔
    (lateBoundary μ ∩ Ioo (-1) 1).Nonempty
  rw [Nat.cast_one, Set.one_le_encard_iff_nonempty]

theorem driver_unit_meas : MeasurableSet Local18.unitEvent := by
  rw [driver_unit_event]
  exact unitBoundary_meas

theorem driver_probability (K : Law) (μ : FM) :
    Local18.unitProbability (K 1) μ = HOne K μ := by
  rw [Local18.unitProbability, driver_unit_event, HOne]
  exact integral_indicator_one unitBoundary_meas

theorem driver_weight (μ : FM) : Local18.weight μ = lateV μ := by
  rw [Local18.weight_eq, lateV]
  by_cases h : μ = 0
  · subst μ
    have hz : Local18.moment 0 128 = 0 := by simp [Local18.moment]
    rw [restoreZero_zero, hz, Real.zero_rpow (by norm_num), zero_div]
  · rw [restoreZero, dite_eq_left h]
    rfl

theorem driver_hone_upper {K : Law} {γ k B : ℝ}
    (data : Local18.powerDrivers.{v} K γ)
    (bands : Local18.positiveBands (K 1) k γ B) (hb : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ μ, HOne K μ ≤ D * lateV μ) ∧
      ∀ μ, (K 1 μ).real (unitMany 1) ≤ D * lateV μ := by
  obtain ⟨D,hd,h⟩ := Local18.absorbing_driver_upper data driver_unit_meas bands hb
  have upper (μ : FM) : HOne K μ ≤ D * lateV μ := by
    rw [← driver_probability, ← driver_weight]
    exact h μ
  refine ⟨D, hd, upper, fun μ => ?_⟩
  rw [driver_unit_many]
  exact upper μ

/- Check both consumers with one and the same constant. The parameter of
positiveBands is independent of the exponent used by the physical chain. -/
example {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ k B b M C r : ℝ}
    (data : Local18.powerDrivers.{v} K γ)
    (bands : Local18.positiveBands (K 1) k γ B) (hn : 0 ≤ B)
    (actual : actualLaw.{v} K α γ) (hX : realizedHeat K α (translated 0) p G X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hc : 0 ≤ C) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K (powerIndex α γ) b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K (powerIndex α γ) b))^[n] V μ ≤ C * r^n * V μ) :
    (∀ᵐ ω ∂p, ω ∈ Cover11.hit (terminalBoundary X) (Icc (-1) 1) →
      ∃ᶠ i in atTop, ∃ j, ω ∈ visitEvent (powerIndex α γ) b M X i j) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n j, p.real (cellHit (terminalBoundary X) (outerWindow b n j)) ≤
      D * C * heatKernel 128 0 ^ (1/4 : ℝ) * r^n := by
  obtain ⟨D,hd,upper,_⟩ := driver_hone_upper data bands hn
  have times : ∀ i, (past G hb.1 hb.2) i = G (1-b^i).toNNReal := fun _ => rfl
  refine ⟨(boundary_visits actual rfl hX times hb hm hc hd hr off hg upper).2, D, hd, ?_⟩
  have reg : ∀ᵐ ω ∂p, X 1 ω ∈ Shift.regularMeasures := by
    obtain ⟨f,_,hf⟩ := hX.1.fixed 1 one_pos
    filter_upwards [hf] with ω hw
    exact ⟨f ω,hw⟩
  have starts := (actual_states actual).1
  let _ : IsMarkovKernel (K 1) := atStart.markov starts 1
  exact (outer_cell_hit_bound hX.1.adapted hX.2.2.1 hX.1.initial reg hb
    (actual_scaling actual) (fun μ => (starts μ).heat b ⟨hb.1,hb.2.le⟩)
    hm hc hd ((Real.sqrt_nonneg b).trans hr.1) off hg upper).2.2

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.driver_unit_event
#print axioms Unified.Theory11.SpectralCover.driver_unit_event
#check Unified.Theory11.SpectralCover.driver_unit_many
#print axioms Unified.Theory11.SpectralCover.driver_unit_many
#check Unified.Theory11.SpectralCover.driver_unit_meas
#print axioms Unified.Theory11.SpectralCover.driver_unit_meas
#check Unified.Theory11.SpectralCover.driver_probability
#print axioms Unified.Theory11.SpectralCover.driver_probability
#check Unified.Theory11.SpectralCover.driver_weight
#print axioms Unified.Theory11.SpectralCover.driver_weight
#check Unified.Theory11.SpectralCover.driver_hone_upper
#print axioms Unified.Theory11.SpectralCover.driver_hone_upper
#check Unified.Local18.absorbing_driver_upper
#print axioms Unified.Local18.absorbing_driver_upper
#check Unified.Local18.weight_eq
#print axioms Unified.Local18.weight_eq
#check Unified.Local18.unitProbability
#print axioms Unified.Local18.unitProbability
#check Unified.Local18.unitEvent
#print axioms Unified.Local18.unitEvent
#check Unified.Local17.Physical.unitBoundary_meas
#print axioms Unified.Local17.Physical.unitBoundary_meas
#check Unified.Local17.Physical.HOne
#print axioms Unified.Local17.Physical.HOne
#check Unified.Local17.Physical.lateV
#print axioms Unified.Local17.Physical.lateV
#check Unified.Local17.Physical.unitMany
#print axioms Unified.Local17.Physical.unitMany
#check Unified.Local17.Physical.boundary_visits
#print axioms Unified.Local17.Physical.boundary_visits
#check Unified.Theory11.SpectralCover.outer_cell_hit_bound
#print axioms Unified.Theory11.SpectralCover.outer_cell_hit_bound
