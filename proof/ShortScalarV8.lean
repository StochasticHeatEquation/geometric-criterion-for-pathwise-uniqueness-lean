import Unified.DotTakeover.WindowStop05
import Unified.DotTakeover.WindowBackward05
import Unified.ConvWalsh
import Unified.ConvStable
import Unified.TailInterface

/- V8 short-backward-heat-proof. The maximal estimate below uses the
   scalar integral of the actual solution, at all times on one event. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.ShortV8
open ClockRoot ShortInput05 HeatStart Mild RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u b : Paths.Field Ω}
  {a γ q D x : ℝ} {δ : ℝ≥0} {L : Driver P F a} {c : Scheme a}

def oscillation (δ : ℝ≥0) (D x : ℝ) (ν : FiniteMeasure ℝ) (Y : ℝ≥0 → FiniteMeasure ℝ) :=
  ⨆ s ≤ δ, ‖evolve (Y s) (D-s) x - evolve ν D x‖ₑ

def normedPeak (δ : ℝ≥0) (D x : ℝ) (ν : FiniteMeasure ℝ) (Y : ℝ≥0 → FiniteMeasure ℝ) :=
  oscillation δ D x ν Y / (1 + ENNReal.ofReal (evolve ν D x))

def amount (δ : ℝ≥0) (a D x : ℝ) (b : Paths.Field Ω) (ω : Ω) :=
  ∫⁻ p, cost a D x b ω p ∂Clock.spaceTime δ

theorem cost_joint (hb : Paths.PredictableField F.predictable b) :
    Measurable (Function.uncurry (cost a D x b)) :=
  (((((w_meas D x).comp measurable_snd).mul (read_meas hb).ennreal_toReal).norm).pow_const a).ennreal_ofReal

theorem amount_meas (hb : Paths.PredictableField F.predictable b) :
    Measurable (amount δ a D x b) := by
  unfold amount Clock.spaceTime
  exact (cost_joint hb).lintegral_prod_right'

set_option maxHeartbeats 900000 in
theorem clock_raw (hb : Paths.PredictableField F.predictable b) (ha : 0 ≤ a) :
    Tail.clock a 0 δ (Window05.raw b δ D x) = amount δ a D x b := by
  funext ω
  have hm := (cost_joint (a:=a) (D:=D) (x:=x) hb).comp (measurable_prodMk_left (x:=ω))
  change Measurable (cost a D x b ω) at hm
  rw [Tail.clock, NNReal.coe_zero, amount, Clock.spaceTime, lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hi : t.toNNReal ∈ Ioc 0 δ :=
    ⟨Real.toNNReal_pos.mpr ht.1, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
  apply lintegral_congr
  intro y
  simp only [Window05.raw, Gaussian.integrand, onTime, indicator_of_mem hi,
    MildKernel.φ, Real.coe_toNNReal _ ht.1.le, Real.rpow_one, cost, w,
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem energy_finite (h : SchemePath L c γ μ X u) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ) :
    energy P δ a γ D x c u ≠ ∞ := by
  obtain ⟨hk, he⟩ := short_regularized_clock h hδ hu hD hd x
  have had := path_range h
  have hj := mul_pos (zero_lt_one.trans had.lower) had.pos
  have hj' : a*γ ≤ 2 := by rw [mul_comm]; exact had.high
  have ht : 0 ≤ θ (a*γ) := by unfold θ; linarith
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht ENNReal.coe_ne_top) hk)
    (ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.rpow_ne_top_of_nonneg hj.le
      ENNReal.ofReal_ne_top⟩)) he

theorem peak_agreement {M : ℝ≥0 → Ω → ℝ} (hz : ∀ᵐ ω ∂P, ∀ t ≤ (0:ℝ≥0), M t ω = 0)
    (he : ∀ᵐ ω ∂P, ∀ s ≤ δ, evolve (X s ω) (D-s) x = evolve μ D x + M s ω) :
    (fun ω => oscillation δ D x μ (fun s => X s ω)) =ᵐ[P] Tail.maximum 0 δ M := by
  filter_upwards [Tail.maximum_eq hz δ,he] with ω hmax h
  rw [hmax]
  unfold oscillation Tail.peak Tail.size
  exact iSup_congr fun s => iSup_congr fun hs => by rw [h s hs, add_sub_cancel_left]

omit m in
theorem raw_window (b : Paths.Field Ω) (δ : ℝ≥0) (D x : ℝ) :
    (fun s ω y => inner ℝ (1:ℝ) (Tail.window 0 δ (Window05.raw b δ D x) s ω y)) =
      Window05.raw b δ D x := by
  funext s ω y
  by_cases hs : s ∈ Ioc 0 δ <;> simp [Tail.window,Window05.raw,Gaussian.integrand,onTime,hs]

omit m in
theorem raw_mark (b : Paths.Field Ω) (δ : ℝ≥0) (D x : ℝ) :
    Stable.markedSlice (fun ω s y => inner ℝ (1:ℝ) (Window05.raw b δ D x s ω y))
      0 δ univ = Stable.timeMarkField 1 b (onTime δ (MildKernel.φ D x)) := by
  funext z
  by_cases hs : z.2.1 ∈ Ioc 0 δ <;>
    simp [Stable.markedSlice,Stable.timeMarkField,Window05.raw,Gaussian.integrand,onTime,hs]

set_option maxHeartbeats 1200000 in
theorem raw_moment (h : SchemePath L c γ μ X u) (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ) (hq : 1 ≤ q) (hqa : q < a) :
    (∫⁻ ω, oscillation δ D x μ (fun s => X s ω) ^ q ∂P) ≤
      noiseConstant a q * energy P δ a γ D x c u ^ (q/a) := by
  have ht : (δ:ℝ) < D := by linarith
  have ha := zero_lt_one.trans (path_range h).lower
  have hb := amplitude_pred c γ (inputs h).2.2.2.predictable
  have hp : Tail.Pred F (Window05.raw (amplitude c γ u) δ D x) :=
    Gaussian.predictable_integrand hb 1 (MildKernel.good_onTime ht x).1
  have hc := clock_raw (δ:=δ) (D:=D) (x:=x) hb ha.le
  have hm : Measurable (Tail.clock a 0 δ (Window05.raw (amplitude c γ u) δ D x)) :=
    by rw [hc]; exact amount_meas hb
  have hf : ∀ᵐ ω ∂P, Tail.clock a 0 δ (Window05.raw (amplitude c γ u) δ D x) ω ≠ ∞ := by
    rw [hc]
    exact (ae_lt_top (amount_meas hb) (μ:=P) (energy_finite h hδ hu hD hd x)).mono
      (fun _ hw => hw.ne)
  have he : (∫⁻ ω, Tail.clock a 0 δ (Window05.raw (amplitude c γ u) δ D x) ω ∂P) =
      energy P δ a γ D x c u :=
    congrArg (fun f : Ω → ℝ≥0∞ => ∫⁻ ω, f ω ∂P) hc
  have hqp := zero_lt_one.trans_le hq
  rw [← he]
  refine le_trans ?_ (mul_le_mul_right (RootAux.prob_power (P:=P) (div_pos hqp ha)
    ((div_le_one ha).mpr hqa.le) hm) (noiseConstant a q))
  obtain ⟨I,hI,hX⟩ := Window05.physical h ht x
  obtain ⟨ι,hι,⟨basis⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  cases L with
  | white W =>
    obtain ⟨M,j⟩ := Tail.walsh_exists basis W hp hf
    have hs := j.scalarize 1
    rw [raw_window] at hs
    obtain ⟨_,_,hv⟩ := hs
    obtain ⟨_,_,hi⟩ := hI
    have hx : ∀ᵐ ω ∂P, ∀ s ≤ δ, evolve (X s ω) (D-s) x = evolve μ D x + M s ω := by
      filter_upwards [hX,hi,hv] with ω hw h1 h2 s hsd
      rw [hw s hsd,h1 s]
      simpa only [Real.inner_apply,mul_one,one_mul] using! congrArg (evolve μ D x + ·) (h2 s).symm
    have heq : (∫⁻ ω, oscillation δ D x μ (fun s => X s ω) ^ q ∂P) =
        ∫⁻ ω, Tail.maximum 0 δ M ω ^ q ∂P :=
      lintegral_congr_ae ((peak_agreement j.zero hx).pow_const q)
    rw [heq,noiseConstant,dite_eq_right (by simp)]
    simpa only [Measure.restrict_univ] using j.gaussian_maximal_clock (G:=univ) MeasurableSet.univ hq
  | @marked α N =>
    obtain ⟨M,j⟩ := Tail.jump_exists basis N hp MeasurableSet.univ hf
    have hs := j.scalarize hp MeasurableSet.univ hf 1
    rw [raw_mark] at hs
    change Stable.Compensated N (Stable.timeMarkField 1 (amplitude c γ u)
      (onTime δ (MildKernel.φ D x))) I at hI
    have hx : ∀ᵐ ω ∂P, ∀ s ≤ δ, evolve (X s ω) (D-s) x = evolve μ D x + M s ω := by
      filter_upwards [hX,hI.unique hs] with ω hw heq s hsd
      rw [hw s hsd,heq s]
      simp
    have heq : (∫⁻ ω, oscillation δ D x μ (fun s => X s ω) ^ q ∂P) =
        ∫⁻ ω, Tail.maximum 0 δ M ω ^ q ∂P :=
      lintegral_congr_ae ((peak_agreement j.zero hx).pow_const q)
    rw [heq,noiseConstant,dite_eq_left α.property]
    simpa only [Measure.restrict_univ] using
      j.moment hp MeasurableSet.univ (G:=univ) MeasurableSet.univ hq hqa

end Unified.Local16.ShortV8
