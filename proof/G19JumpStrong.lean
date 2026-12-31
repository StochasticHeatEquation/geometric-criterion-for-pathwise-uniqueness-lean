import G19JumpEarly

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.Theory10 Unified.Couple.Lip Unified.Conv Unified.Stable
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {R S T r t d : ℝ≥0} {K : Flow} {U : Set ℝ}
    {τ : Ω → WithTop ℝ≥0} {L : ℝ} {α : ℝ} {a : Stable.Index}
    {b u v f : Field Ω} {M N Z : ℝ≥0 → Ω → Conv.Space}

theorem short_finite [F.IsRightContinuous] (K : Flow)
    (hb : Multiplier F U b L) (hU : MeasurableSet U) (hv : volume U ≠ ∞)
    (hp : PredictableField F f) (ha : 0 < α) (ha' : α ≤ 2)
    (n : ℕ) (S T : ℝ≥0) (w : Ω) :
    Tail.clock α 0 T (Theory10.drive (branch K) S b (stopField (energyStop f n) f)) w ≠ ∞ := by
  have hτ := hp.isStoppingTime_energyStop n
  have hf : cost (energyStop f n) f S w ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)).ne
      (cost_point hp n S w)
  have hz : cost (energyStop f n) f 0 w = 0 := by simp [cost,Clock.spaceTime]
  have h := short_clock (branch K) hb hU hp hτ ha ha' (le_of_eq (zero_add S).symm) hz T
  have he := ne_top_of_le_ne_top (ENNReal.mul_ne_top (factor_finite ha ha' (.inr hv) S)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)) h
  intro htop
  apply he
  exact (congrArg (fun x : ℝ≥0∞ => x ^ (1/α)) htop).trans
    (ENNReal.top_rpow_of_pos (one_div_pos.mpr ha))

theorem unstop_signed [F.IsRightContinuous] (h : PredictableField F f)
    (hf : ∀ᵐ w ∂P, MemLp (slice f w) 2 (Clock.spaceTime T))
    (hz : ∀ n, (∫⁻ w, cost (energyStop f n) f T w ∂P) = 0) :
    ∀ᵐ w ∂P, slice f w =ᵐ[Clock.spaceTime T] 0 := by
  have ha := ae_all_iff.mpr (fun n =>
    (lintegral_eq_zero_iff (cost_meas (h.isStoppingTime_energyStop n) h T)).mp (hz n))
  filter_upwards [hf,ha] with w hw hw'
  have he := hw.eLpNorm_lt_top
  rw [norm_energy h] at he
  have ht : pathEnergy f T w ≠ ∞ := by
    intro hh
    rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl _ he
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  have hs : (T : WithTop ℝ≥0) ≤ energyStop f n w := by
    rw [← not_lt, energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hn.not_ge (hl.le.trans (pathEnergy_mono _ _ hst.le))
  have hae := (eLpNorm_eq_zero_iff (p:=2) (by norm_num)
    (f:=slice (stopField (energyStop f n) f) w) (μ:=Clock.spaceTime T)).mp (hw' n)
  rw [spaceTime_eq] at hae ⊢
  filter_upwards [hae, ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp hp'
  have h1 : 0 < p.1.toNNReal := Real.toNNReal_pos.mpr hp'.1
  have h2 := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hp'.2)).trans hs
  simpa only [slice,stopField,ite_eq_left (And.intro h1 h2)] using hp


variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}

/-- The mark set is univ in every stochastic integral. The first moment
is finite after the solution difference is stopped at finite path energy. -/
theorem contract_marked (hm : Witness D K T b u M) (hn : Witness D K T b v N)
    (hp : PredictableField F (u-v)) (e : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      slice (u-v) w p = M T w p - N T w p)
    (hb : Multiplier F U b L) (hU : MeasurableSet U) (hv : volume U ≠ ∞) (n : ℕ) :
    (∫⁻ w, cost (energyStop (u-v) n) (u-v) T w ∂P) = 0 := by
  let τ := energyStop (u-v) n
  let C := ENNReal.ofReal (Tail.stableConst (finiteConstant a).toReal a.val 1)
  have ha := zero_lt_one.trans a.property.1
  have ha' := a.property.2.le
  have hτ : IsStoppingTime F τ := hp.isStoppingTime_energyStop n
  have hfac := factor_finite ha ha' (.inr hv) T
  have hc : C ≠ ∞ := ENNReal.ofReal_ne_top
  apply all_windows (B:=L) (ENNReal.mul_ne_top hc hfac) (cost_finite hp n)
    (by simp [cost,Clock.spaceTime])
  intro r S d ht htr hr
  have hz := (lintegral_eq_zero_iff (cost_meas hτ hp r)).mp hr
  have hpr := Theory10.drive_pred (branch K) hb (hp.stopField hτ) S
  have he := stopped_bound hm hn hp e hτ ht hpr
    (ae_of_all _ (short_finite K hb hU hv hp ha ha' n S T))
  rw [mul_assoc]
  refine he.trans (mul_le_mul_right ?_ _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ hfac]
  apply lintegral_mono_ae
  filter_upwards [hz] with w hw
  exact (short_clock (branch K) hb hU hp hτ ha ha' htr hw T).trans
    (mul_le_mul_left (factor_mono ha ha' ht) _)

theorem marked_common (hm : Witness D K T b u M) (hn : Witness D K T b v N)
    (hu : Group16Stop.FieldL2 P F T u) (hv : Group16Stop.FieldL2 P F T v)
    (hb : Multiplier F U b L) (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (e : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T, slice (u-v) w p = M T w p - N T w p) :
    ∀ᵐ w ∂P, slice u w =ᵐ[Clock.spaceTime T] slice v w := by
  have h := hu.sub hv
  have hz := unstop_signed h.pred h.mem (contract_marked hm hn h.pred e hb hU hfin)
  filter_upwards [hz] with w hw
  filter_upwards [hw] with p hp
  exact sub_eq_zero.mp hp

end SHEUnified.Group19.Killed.Full
end
