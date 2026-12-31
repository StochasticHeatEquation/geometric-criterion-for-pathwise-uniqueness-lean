/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Density.lean. -/
import Unified.MildSemigroup
import Unified.Local17.PinJointCentered
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory Filter Set Unified Gaussian Mild G17Closed.Conditional SheTheorem
open scoped Topology NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace G17Closed.Joint

theorem heat_far {r d z : ℝ} (hr : 0 < r) (hd : 0 < d) (hz : d ≤ |z|) :
    heatKernel r z ≤ (Real.sqrt (2*Real.pi))⁻¹ * (2 * Real.sqrt r / d^2) := by
  have hd' : d^2 ≤ z^2 := by simpa using pow_le_pow_left₀ hd.le hz 2
  have hl : d^2 / (2*r) ≤ Real.exp (z^2/(2*r)) :=
    (div_le_div_of_nonneg_right hd' (by positivity)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [heatKernel,ite_eq_left hr,neg_div,Real.exp_neg,Real.sqrt_mul (by positivity),mul_inv]
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hl)
    (show 0 ≤ (Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt r)⁻¹ by positivity) |>.trans ?_) |>.trans' ?_
  · rw [one_div,inv_div]
    have hs := Real.sq_sqrt hr.le
    have hp := Real.sqrt_pos.mpr hr
    apply le_of_eq
    field_simp
    nlinarith
  · simp [one_div]

theorem density_limit (ν : FiniteMeasure ℝ) (w : ℝ → ℝ≥0) (hw : Continuous w)
    (he : (ν : Measure ℝ) = Paths.densityMeasure w) (x : ℝ) :
    Tendsto (fun r => HeatStart.evolve ν r x) (𝓝[>] 0) (𝓝 (w x : ℝ)) := by
  let v : ℝ → ℝ := fun y => (w y : ℝ)
  have hv : Continuous v := NNReal.continuous_coe.comp hw
  let B := v x + 1
  have hb : 0 ≤ B := add_nonneg (w x).val_nonneg zero_le_one
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => min (v y) B,hv.min continuous_const⟩ B (by
      intro y z
      rw [Real.dist_eq, abs_le]
      change -B ≤ min (v y) B - min (v z) B ∧ min (v y) B - min (v z) B ≤ B
      have h (a) : 0 ≤ min (v a) B := le_min (w a).val_nonneg hb
      constructor <;> linarith [h y,h z,min_le_right (v y) B,min_le_right (v z) B])
  obtain ⟨d,hd,hdist⟩ := Metric.eventually_nhds_iff.mp
    (hv.continuousAt.eventually (gt_mem_nhds (show v x < B by unfold B; linarith)))
  let δ : FiniteMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩
  have hk (r y : ℝ) : HeatStart.evolve δ r y = heatKernel r (x-y) := by
    simp only [HeatStart.evolve,show (δ : Measure ℝ) = Measure.dirac x from rfl,integral_dirac]
    rw [← heatKernel_neg,neg_sub]
  have ht : Tendsto (fun r => Gaussian.pair δ (heat g r)) (𝓝[>] 0) (𝓝 (w x : ℝ)) := by
    have hh := (pair_heat_cont δ g).continuousWithinAt (x:=0) (s:=Ioi 0)
    have h0 : Gaussian.pair δ (heat g 0) = (w x : ℝ) := by
      simp only [Gaussian.pair,show (δ : Measure ℝ) = Measure.dirac x from rfl,integral_dirac,heat_zero]
      exact min_eq_left (show v x ≤ B by unfold B; linarith)
    rw [← h0]
    exact hh
  let L (r : ℝ) := (Real.sqrt (2*Real.pi))⁻¹ * (2 * Real.sqrt r / d^2)
  have hL : Tendsto (fun r => L r * ν.toMeasure.real univ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r => L r * ν.toMeasure.real univ) := by unfold L; fun_prop
    simpa [L] using (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have hbound : ∀ᶠ r in 𝓝[>] (0:ℝ), Gaussian.pair δ (heat g r) ≤ HeatStart.evolve ν r x ∧
      HeatStart.evolve ν r x ≤ Gaussian.pair δ (heat g r) + L r * ν.toMeasure.real univ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hi := HeatStart.slice_integrable ν hr x
    have hu := integrable_const (μ:=ν.toMeasure) (L r)
    rw [he,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul hw.measurable] at hi hu
    have hg : Integrable (fun y => heatKernel r (x-y)*g y) :=
      (integrable_heatKernel_sub hr x).mul_bdd g.continuous.aestronglyMeasurable
        (ae_of_all _ fun y => g.norm_coe_le_norm y)
    rw [← pair_heat δ g hr]
    simp_rw [hk]
    unfold HeatStart.evolve
    rw [he,Paths.densityMeasure,integral_withDensity_eq_integral_smul hw.measurable]
    have hr' (y) : heatKernel r (x-y) * g y ≤ w y • heatKernel r (x-y) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left (v y) B) (heatKernel_nonneg _ _)
    refine ⟨integral_mono hg hi hr',?_⟩
    have heq : L r * ν.toMeasure.real univ = ∫ y, w y • L r := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, setIntegral_univ,he,
        Paths.densityMeasure,integral_withDensity_eq_integral_smul hw.measurable]
    rw [he,Paths.densityMeasure] at heq
    rw [heq,← integral_add hg hu]
    apply integral_mono hi (hg.add hu)
    intro y
    change v y * heatKernel r (x-y) ≤ heatKernel r (x-y) * min (v y) B + v y * L r
    by_cases h : |x-y| < d
    · rw [min_eq_left (hdist (by rwa [dist_comm,Real.dist_eq])).le,mul_comm]
      exact le_add_of_nonneg_right (mul_nonneg (w y).val_nonneg (by unfold L; positivity))
    · exact (mul_le_mul_of_nonneg_left (heat_far hr hd (le_of_not_gt h)) (w y).val_nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg (heatKernel_nonneg _ _) (le_min (w y).val_nonneg hb)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht (by simpa using ht.add hL)
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
    {J : Test → Ω → ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}

theorem unscale {r m k γ C : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (q : ℝ≥0∞) (Z : Ω → ℝ)
    (h : eLpNorm (fun ω => Z ω / r^k) q P ≤ ENNReal.ofReal (C * (1 + (m / r^k)^γ))) :
    eLpNorm Z q P ≤ ENNReal.ofReal (C * (r^k + r^(k*(1-γ))*m^γ)) := by
  have hk : 0 < r^k := by positivity
  have he : (r^k) • (fun ω => Z ω / r^k) = Z := by
    ext ω
    exact mul_div_cancel₀ _ hk.ne'
  calc
    _ = eLpNorm ((r^k) • (fun ω => Z ω / r^k)) q P := by rw [he]
    _ ≤ ‖r^k‖ₑ * ENNReal.ofReal (C * (1 + (m / r^k)^γ)) := by
      rw [eLpNorm_const_smul]
      exact mul_le_mul_right h _
    _ = _ := by
      rw [Real.eNorm_of_nonneg hk.le,← ENNReal.ofReal_mul hk.le,
        Real.div_rpow hm hk.le,mul_sub,mul_one,Real.rpow_sub hr,Real.rpow_mul hr.le]
      congr 1
      ring

def SmoothedBound (P : Measure Ω) (μ : FiniteMeasure ℝ) (J : Test → Ω → ℝ)
    (T : ℝ≥0) (k γ q C : ℝ) : Prop :=
  ∀ r : ℝ, (T:ℝ) < r → ∀ x,
    eLpNorm (fun ω => J (onTime T (MildKernel.φ r x)) ω / r^k) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C * (1 + (HeatStart.evolve μ r x / r^k)^γ))

theorem centered_density (op : Operator P X T J) (ht : 0 < T)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (hm : Measurable (X T))
    (w : Ω → ℝ → ℝ≥0) (hw : ∀ x, Measurable fun ω => w ω x)
    (hd : ∀ᵐ ω ∂P, Continuous (w ω) ∧ (X T ω : Measure ℝ) = Paths.densityMeasure (w ω))
    {k γ q C : ℝ} (hg : 0 ≤ γ) (bound : SmoothedBound P μ J T k γ q C) (x : ℝ) :
    eLpNorm (fun ω => (w ω x : ℝ) - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C * ((T:ℝ)^k + (T:ℝ)^(k*(1-γ))*HeatStart.evolve μ T x^γ)) := by
  let r (n : ℕ) := (T:ℝ) + 1 / ((n:ℝ)+1)
  have ht' : 0 < (T:ℝ) := ht
  have hr (n) : (T:ℝ) < r n := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto r atTop (𝓝 (T:ℝ)) := by
    simpa [r] using (tendsto_const_nhds (x:=(T:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hj := (HeatStart.joint_continuous μ ht' x).tendsto.comp (hl.prodMk_nhds (tendsto_const_nhds (x:=x)))
  let Z := fun n => J (onTime T (MildKernel.φ (r n) x))
  have he (n) := op.smoothed hc hi (hr n) x
  have hmz (n) : AEStronglyMeasurable (Z n) P := by
    have hp := sub_pos.mpr (hr n)
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun y => heatKernel (r n - T) (x-y),(continuous_heatKernel hp).comp
        (continuous_const.sub continuous_id)⟩ (heatKernel (r n - T) 0) (by
          intro y z
          rw [Real.dist_eq,abs_le]
          dsimp
          constructor <;> linarith [heatKernel_nonneg (r n - T) (x-y),
            heatKernel_nonneg (r n - T) (x-z),heatKernel_le_at_zero hp (x-y),heatKernel_le_at_zero hp (x-z)])
    apply (((pairing_measurable g).comp hm).sub (measurable_const (a:=HeatStart.evolve μ (r n) x))).aestronglyMeasurable.congr
    filter_upwards [he n] with ω h
    exact sub_eq_iff_eq_add'.mpr h
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 ((w ω x : ℝ) - HeatStart.evolve μ T x)) := by
    filter_upwards [hd,ae_all_iff.mpr he] with ω h h'
    have hsub : Tendsto (fun n => r n - T) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hl.sub_const (T:ℝ),Eventually.of_forall fun n => sub_pos.mpr (hr n)⟩
    exact (((density_limit _ _ h.1 h.2 x).comp hsub).sub hj).congr'
      (Eventually.of_forall fun n => sub_eq_iff_eq_add'.mpr (h' n))
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm hmz _
    (((NNReal.continuous_coe.measurable.comp (hw x)).sub measurable_const).aestronglyMeasurable) hlim).trans
  have hpow (a : ℝ) := (Real.continuousAt_rpow_const _ a (Or.inl ht'.ne')).tendsto.comp hl
  have hx := (Real.continuousAt_rpow_const _ γ (Or.inr hg)).tendsto.comp hj
  have hright := ENNReal.tendsto_ofReal (((hpow k).add ((hpow (k*(1-γ))).mul hx)).const_mul C)
  exact (liminf_le_liminf (Eventually.of_forall fun n =>
    unscale (ht'.trans (hr n)) (HeatStart.nonneg μ (r n) x) _ (Z n) (bound _ (hr n) x))).trans_eq hright.liminf_eq

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {α γ : ℝ} {u : Paths.Field Ω}

theorem predictable_of_smoothed (path : Paths.PathData P F α μ X u)
    {t C q : ℝ} (ht : 0 < t) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (hq : (α < 2 ∧ q = α * γ) ∨ (α = 2 ∧ 2 ≤ q))
    (op : ∀ s ∈ Ioc 0 t, Operator P X s.toNNReal J)
    (bound : ∀ s ∈ Ioc 0 t, SmoothedBound P μ J s.toNNReal (scaling α γ) γ q C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod volume,
      (α < 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ (α * γ) ∂P) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(α * γ) / 2)))) ∧
      (α = 2 → (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (K * (1 + p.1 ^ (-(1/2 : ℝ))))) := by
  apply predictable_moments_of_centered path ht ha ha' hg hg' hc hq
  intro s hs w hm hw hd y
  have hγ : 0 ≤ γ := (div_nonneg zero_le_one (zero_le_one.trans ha.le)).trans hg
  have h := centered_density (op s hs) (Real.toNNReal_pos.mpr hs.1)
    path.cadlag path.initial path.adapted.measurable w
    (fun x => hm.comp (measurable_id.prodMk (measurable_const (a:=x))))
    (hd.mono fun ω h => ⟨hw ω,h⟩) hγ (bound s hs) y
  simpa only [Real.coe_toNNReal _ hs.1.le] using h

end G17Closed.Joint
