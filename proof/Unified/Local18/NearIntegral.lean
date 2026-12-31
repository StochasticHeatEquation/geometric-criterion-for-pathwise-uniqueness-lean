import Unified.Local18.WindowData

/-! Integrability before the spatial decomposition. In particular the
real integral on the right of the split can be computed by Tonelli
without assuming the split itself. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

theorem near_integral {u : Paths.Field Ω} {α : ℝ}
    (p : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ} (hr : 4 ≤ R) (hab : b-a = 1)
    (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (hz : IntegrableOn (fullSlice P X a b R d j C g n) (Ioc 0 (stepTime n / 2)))
    (tests : ∀ i,
      let l := probe (barrier d j C n) i
      LaplaceTest (P.restrict (lives X a b R d j C g n))
        (backwardWindow X a b R n) (windowDrift X u a b R (d+j) j n l)
        (stepTime n / 2).toNNReal l (d+j)) :
    Integrable (nearField X u a b R n) (nearLaw P X a b R d j C g n) ∧
    (∫ z, nearField X u a b R n z ^ j ∂nearLaw P X a b R d j C g n) ≤
      clockFactor d * barrier d j C n ^ d *
        (nearPrice R (d+j) j * liveHeat P X (lives X a b R d j C g) a b R n) := by
  have mw := near_weight_meas h.adapted h.cadlag a b R d j C g n
  have mf := field_meas h.predictable h.adapted h.cadlag a b R d j C g n
  have bound := near_mass p h.adapted h.initial h.fixed hr hab mw hz
  have finite : IsFiniteMeasure (nearLaw P X a b R d j C g n) :=
    ⟨bound.trans_lt ENNReal.ofReal_lt_top⟩
  have hp := nearLength_pos hr
  have hx := floorHeat_pos
  have hk : 0 ≤ nearPrice R (d+j) j := by unfold nearPrice; positivity
  have hm := liveHeat_nonneg P X (lives X a b R d j C g) a b R n
  have hb : 0 < barrier d j C n := by
    have := barrier_pos hc d j
    unfold barrier stepRatio
    positivity
  have hf := near_field_nonneg mw hr u
  have supp := near_support mw
  suffices it : Integrable (fun z => nearField X u a b R n z ^ j) (nearLaw P X a b R d j C g n) ∧
      (∫ z, nearField X u a b R n z ^ j ∂nearLaw P X a b R d j C g n) ≤
        clockFactor d * barrier d j C n ^ d *
          (nearPrice R (d+j) j * liveHeat P X (lives X a b R d j C g) a b R n) from
    ⟨near_integrable hj mf.1 hf it.1,it.2⟩
  refine weighted_clock hb (mul_nonneg hk hm) hd hj hf mf.1 supp ?_
  intro i
  have hl : 0 < probe (barrier d j C n) i := by unfold probe; positivity
  have h₀ := (window_martingale p h.adapted h.initial h.fixed a b R n
    (lives_meas h.adapted a b R d j C g n)).integrable 0
  have hn (t) (_ : t ≤ (stepTime n / 2).toNNReal) :
      0 ≤ᵐ[P.restrict (lives X a b R d j C g n)] backwardWindow X a b R n t := by
    filter_upwards with ω
    change 0 ≤ backwardWindow X a b R n t ω
    unfold backwardWindow
    split_ifs
    · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
    exact measureReal_nonneg
  have z := tilted_from_laplace hl hk h₀ hn (tests i) (mf.2 _)
    (supp.mono fun _ h => h.1) hf (near_drift _ X u hr hd hj mw (mf.2 _))
  rw [backward_start] at z
  exact z

end Unified.Local18
