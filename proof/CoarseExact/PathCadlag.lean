import CoarseExact.PhysicalVariation
import Unified.Local18.FlowCadlag

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1500000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel
variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- Extend the moving test continuously below δ by clamping its parameter.
The resulting bounded continuous two-coordinate test couples the actual
weak finite measure path to time, including atomic original starts. -/
theorem clamped_payoff_cont (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) :
    Continuous (fun p : ℝ × State => Unified.Laplace30.payoff
      (V K e R (max δ p.1)) p.2) := by
  let v (p : ℝ × ℝ) := V K e R (max δ p.1) p.2
  have hs : Continuous (fun p : ℝ × ℝ => max δ p.1) := continuous_const.max continuous_fst
  have hp (p : ℝ × ℝ) : 0 < max δ p.1 := hd.trans_le (le_max_left ..)
  have hpow := hs.rpow_const (p:=-e) (fun p => Or.inl (hp p).ne')
  have hsq : Continuous (fun p : ℝ×ℝ => square R p.2) := by unfold square; fun_prop
  have harg := hsq.neg.div (continuous_const.mul hs)
    (fun p => mul_ne_zero (by norm_num : (4:ℝ)≠0) (hp p).ne')
  have hcont : Continuous v := (continuous_const.mul hpow).mul (Real.continuous_exp.comp harg)
  have hb (p : ℝ×ℝ) : ‖v p‖ ≤ K*δ^(-e) := by
    change ‖V K e R (max δ p.1) p.2‖ ≤ _
    rw [Real.norm_of_nonneg (V_pos hk (hp p)).le]
    refine ((profile_test hk (hp p)).bound p.2).trans ?_
    rw [Real.rpow_neg (hp p).le,Real.rpow_neg hd.le]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (Real.rpow_le_rpow hd.le (le_max_left ..) he.le)) hk.le
  let g : (ℝ×ℝ) →ᵇ ℝ := .ofNormedAddCommGroup v hcont (K*δ^(-e)) hb
  exact (Unified.Local18.continuous_read g).neg.rexp

theorem ordinary_payoff_cadlag (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) :
    ∀ᵐ ω ∂P, IsCadlag (fun t : ℝ≥0 => Unified.Laplace30.payoff
      (V K e R ((T:ℝ)+δ-min t T)) (X (min t T) ω)) := by
  let b := (T:ℝ)+δ
  have hcont := clamped_payoff_cont (K:=K) (e:=e) (R:=R) (δ:=δ) hk he hd
  filter_upwards [(scheme_data sol).cadlag] with ω hw
  have h := ((continuous_const (y:=b)).sub NNReal.continuous_coe).isCadlag.continuous_comp₂
    (φ := fun t η => Unified.Laplace30.payoff (V K e R (max δ t)) η) hw hcont
  have hc := Tail.cadlag_min h T
  convert hc using 1
  funext t
  have ht : ((min t T : ℝ≥0):ℝ) ≤ T := NNReal.coe_le_coe.mpr (min_le_right ..)
  have hs : δ ≤ b-((min t T : ℝ≥0):ℝ) := by dsimp [b]; linarith
  change Unified.Laplace30.payoff (V K e R (b-min t T)) (X (min t T) ω) = Unified.Laplace30.payoff (V K e R (max δ (b-min T t))) (X (min T t) ω)
  rw [min_comm T t,max_eq_right hs]

theorem ordinary_compensated_cadlag (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) :
    ∀ᵐ ω ∂P, IsCadlag (fun t : ℝ≥0 => ordinaryCompensated r γ K e R δ T X a t ω) := by
  filter_upwards [ordinary_payoff_cadlag (K:=K) (e:=e) (R:=R) (δ:=δ) sol hk he hd,
    physical_drift_ac ok sol hk he hR hd] with ω hpay hdr
  let J := fun t : ℝ => ∫ u in (0:ℝ)..t, physicalCoarseDrift r γ K e R δ T X a u ω
  have hm : Continuous (fun t : ℝ≥0 => ((min t T : ℝ≥0):ℝ)) :=
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hmaps : MapsTo (fun t : ℝ≥0 => ((min t T : ℝ≥0):ℝ)) univ (uIcc 0 (T:ℝ)) := by
    intro t _
    rw [uIcc_of_le T.coe_nonneg]
    exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_right ..)⟩
  have hc : Continuous (fun t : ℝ≥0 => J (min t T)) := by
    exact continuousOn_univ.mp (hdr.continuousOn.comp hm.continuousOn hmaps)
  have hh := hpay.sub hc.isCadlag
  convert hh using 1
  funext t
  let t' := min t T
  have ht : t' ≤ T := min_le_right ..
  have he : ordinaryCompensated r γ K e R δ T X a t ω =
      ordinaryCompensated r γ K e R δ T X a t' ω := by
    unfold ordinaryCompensated
    dsimp only [t']
    rw [min_eq_left (min_le_right t T)]
  rw [he,ordinary_physical_identity hR hd ok.pos ht ω]
  rw [← intervalIntegral.integral_of_le t'.coe_nonneg]
  rfl

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.clamped_payoff_cont
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.ordinary_payoff_cadlag
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.ordinary_compensated_cadlag
