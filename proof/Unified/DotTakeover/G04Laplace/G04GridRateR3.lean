import Unified.DotTakeover.G04Laplace.G04GridForwardR4
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable SheTheorem
open Unified.Local16 Unified.Mild Theory05.Walsh
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth Forward

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
    {s t : ℝ≥0} {B : Set Ω}

/-- Physical forward generator intensity, in its exact α and j=αγ powers. -/
def physicalRate (α j : ℝ) (u : Paths.Field Ω) (ν : FiniteMeasure ℝ)
    (l : ℝ) (r : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (HeatStart.evolve ν l y ^ α * (u r ω y:ℝ)^j) ∂volume

theorem stable_rate_physical (a : Index) (u : Paths.Field Ω) (γ h : ℝ) (hh : 0 < h)
    (ν : FiniteMeasure ℝ) (r t : ℝ≥0) (hr : r ∈ Ioc 0 t) (ω : Ω) :
    powerRate a (stableBackwardAmplitude u γ ((t:ℝ)+h/2) t (test ν (h/2) (half_pos hh))) (r,ω) =
      physicalRate a.val (a.val*γ) u ν (h+(t:ℝ)-r) r ω := by
  unfold powerRate physicalRate
  apply lintegral_congr
  intro y
  have hlag : 0 < (t:ℝ)+h/2-r := by linarith [NNReal.coe_le_coe.mpr hr.2]
  have hw := HeatStart.nonneg ν (h+(t:ℝ)-r) y
  have hu := NNReal.coe_nonneg (u r ω y)
  have hγ := Real.rpow_nonneg hu γ
  have ha := (zero_lt_one.trans a.property.1).le
  unfold stableBackwardAmplitude backward onTime
  have hr' : (r,y).1 ∈ Ioc 0 t := hr
  rw [indicator_of_mem hr']
  change ‖Mild.heat (test ν (h/2) (half_pos hh)) ((t:ℝ)+h/2-r) y *
    (u r ω y:ℝ)^γ‖ₑ ^ a.val = _
  rw [heat_test ν (half_pos hh) hlag,show (t:ℝ)+h/2-r+h/2 = h+t-r by ring]
  rw [← ofReal_norm,Real.norm_of_nonneg (mul_nonneg hw hγ),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hγ) ha,Real.mul_rpow hw hγ,
    ← Real.rpow_mul hu,mul_comm γ a.val]

theorem gaussian_rate_physical (u : Paths.Field Ω) (γ h : ℝ) (hh : 0 < h)
    (ν : FiniteMeasure ℝ) (r t : ℝ≥0) (hr : r ∈ Ioc 0 t) (ω : Ω) :
    Forward.gaussianRate (Gaussian.integrand γ u (backward t ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh)))) (r,ω) =
      physicalRate 2 (2*γ) u ν (h+(t:ℝ)-r) r ω := by
  unfold Forward.gaussianRate physicalRate
  apply lintegral_congr
  intro y
  have hlag : 0 < (t:ℝ)+h/2-r := by linarith [NNReal.coe_le_coe.mpr hr.2]
  have hw := HeatStart.nonneg ν (h+(t:ℝ)-r) y
  have hu := NNReal.coe_nonneg (u r ω y)
  have hγ := Real.rpow_nonneg hu γ
  unfold Gaussian.integrand backward onTime
  have hr' : (r,y).1 ∈ Ioc 0 t := hr
  rw [indicator_of_mem hr']
  change ‖(Mild.heat (test ν (h/2) (half_pos hh)) ((t:ℝ)+h/2-r) y *
    (u r ω y:ℝ)^γ)^2‖ₑ = _
  rw [heat_test ν (half_pos hh) hlag,show (t:ℝ)+h/2-r+h/2 = h+t-r by ring]
  rw [← ofReal_norm,Real.norm_of_nonneg (sq_nonneg _),← Real.rpow_two,
    Real.mul_rpow hw hγ,← Real.rpow_mul hu,mul_comm γ (2:ℝ)]

/-- The actual scalar time clock is finite almost everywhere in time and
sample; this removes the toReal truncation without extra expected moments. -/
theorem clock_finite_product (rate : ℝ≥0 × Ω → ℝ≥0∞) (hm : Measurable rate)
    (hfin : ∀ᵐ ω ∂P, cum (fun r => rate (r,ω)) t < ∞) :
    ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 t), ∀ᵐ ω ∂P, rate (r,ω) ≠ ∞ := by
  have he : ∀ᵐ ω ∂P, ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 t), rate (r,ω) ≠ ∞ := by
    filter_upwards [hfin] with ω hω
    have hmω : Measurable (fun r => rate (r,ω)) := hm.comp measurable_prodMk_right
    exact (ae_lt_top hmω hω.ne).mono fun _ hr => hr.ne
  have hS : MeasurableSet {p : ℝ≥0 × Ω | rate p ≠ ∞} := (hm (measurableSet_singleton (∞:ℝ≥0∞))).compl
  exact (Measure.ae_ae_comm hS).mpr he

theorem stable_rate_finite {a : Index} {D : MarkedPRM a P F} (hx : Stable.LocalWeakSolution D γ μ X u)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) (t : ℝ≥0) :
    ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 t), ∀ᵐ ω ∂P,
      powerRate a (stableBackwardAmplitude u γ ((t:ℝ)+h/2) t (test ν (h/2) (half_pos hh)))
        (r,ω) ≠ ∞ := by
  let H := stableBackwardAmplitude u γ ((t:ℝ)+h/2) t (test ν (h/2) (half_pos hh))
  have hR : (t:ℝ) < (t:ℝ)+h/2 := by linarith
  obtain ⟨I,hi,_,_⟩ := stable_backward_trace hx hR _ (test_integrable ν (half_pos hh))
    (test_nonneg ν (half_pos hh))
  have him : Compensated D (driver H) I := hi
  apply clock_finite_product (P:=P) (powerRate a H) ((rate_predictable a him.predictable).mono
    (predictable_le_ambient F) le_rfl)
  filter_upwards [him.localCost t] with ω hw
  change amplitudeClock a H 0 t ω < ∞
  rw [← recover_clock a him.predictable]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw

theorem gaussian_rate_finite {D : WhiteNoise P F} (hx : Gaussian.WeakSolution D γ μ X u)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) (t : ℝ≥0) :
    ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 t), ∀ᵐ ω ∂P,
      Forward.gaussianRate (Gaussian.integrand γ u (backward t ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh))))
        (r,ω) ≠ ∞ := by
  let G₀ := Gaussian.integrand γ u (backward t ((t:ℝ)+h/2) (test ν (h/2) (half_pos hh)))
  have hR : (t:ℝ) < (t:ℝ)+h/2 := by linarith
  obtain ⟨pr,ls,_,_⟩ := gaussian_backward_trace hx hR _ (test_integrable ν (half_pos hh))
    (test_nonneg ν (half_pos hh))
  have hpr : PredictableField F G₀ := pr
  have hls : LocallySquareIntegrable P G₀ := ls
  apply clock_finite_product (P:=P) (Forward.gaussianRate G₀)
    ((gaussianRate_meas hpr).mono (predictable_le_ambient F) le_rfl)
  obtain ⟨n,hn⟩ := exists_nat_gt t
  filter_upwards [hls n] with ω hw
  rw [gaussian_cum_eq hpr]
  exact (pathEnergy_mono G₀ ω hn.le).trans_lt (lt_top_iff_ne_top.mpr hw)

def physicalForwardPayment (α j : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (s t : ℝ≥0) (B : Set Ω) (h : ℝ) (ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioc s t, ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-pair (h+(t:ℝ)-r) (X r ω) ν)) *
    physicalRate α j u ν (h+(t:ℝ)-r) r ω ∂P ∂timeMeasure

theorem stablePayment_physical {a : Index} {D : MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution D γ μ X u) (h : ℝ) (hh : 0 < h)
    (ν : FiniteMeasure ℝ) :
    stablePayment (P:=P) a X u γ s t B h hh ν =
      physicalForwardPayment (P:=P) a.val (a.val*γ) X u s t B h ν := by
  unfold stablePayment physicalForwardPayment
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left bot_le) (stable_rate_finite hx h hh ν t)]
    with r hr hfin
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfin] with ω hw
  rw [ENNReal.ofReal_toReal hw,stable_rate_physical a u γ h hh ν r t
    ⟨lt_of_le_of_lt bot_le hr.1,hr.2⟩ ω]

theorem gaussianPayment_physical {D : WhiteNoise P F} (hx : Gaussian.WeakSolution D γ μ X u)
    (h : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    gaussianPayment (P:=P) X u γ s t B h hh ν =
      physicalForwardPayment (P:=P) 2 (2*γ) X u s t B h ν := by
  unfold gaussianPayment physicalForwardPayment
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left bot_le) (gaussian_rate_finite hx h hh ν t)]
    with r hr hfin
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfin] with ω hw
  rw [ENNReal.ofReal_toReal hw,gaussian_rate_physical u γ h hh ν r t
    ⟨lt_of_le_of_lt bot_le hr.1,hr.2⟩ ω]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.stable_rate_physical
#print axioms G04.Dual.Grid.gaussian_rate_physical
#print axioms G04.Dual.Grid.clock_finite_product
#print axioms G04.Dual.Grid.stablePayment_physical
#print axioms G04.Dual.Grid.gaussianPayment_physical
