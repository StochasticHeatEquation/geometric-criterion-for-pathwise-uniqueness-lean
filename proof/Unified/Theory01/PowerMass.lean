import Unified.Theory01.PowerPicard

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

/-- The integrals in this file use the actual power on the local strip. -/
def rate (α : ℝ) (v : Field) (r : ℝ) := ∫ y, v r y ^ α

theorem Cone.eq_power (p : Cone μ h v) (α : ℝ) (ht : t ∈ Ioc 0 h) :
    reaction α v t = fun x => v t x ^ α := by
  funext x
  exact congrArg (fun z : ℝ => z ^ α) (max_eq_right (p.range t ht x).1)


/-- The time interval in this invariant can be arbitrarily long. -/
structure Evolution (α c h R : ℝ) (μ : Start) (v : Field) : Prop where
  lower : 1 < α
  upper : α ≤ 2
  coeff : 0 ≤ c
  horizon : 0 < h
  rad : 0 ≤ R
  mass : 2 * μ.toMeasure.real univ ≤ R
  limit_cone : Cone μ h v
  fixed : ∀ {t}, t ∈ Ioc 0 h → ∀ x, v t x = step μ α c v t x

theorem Setup.solved (s : Setup α c h R μ) : Evolution α c h R μ (localFlow α c μ) :=
  ⟨s.lower,s.upper,s.coeff,s.horizon,s.rad,s.mass,s.limit_cone,fun ht => s.fixed ht⟩

theorem Cone.ball (p : Cone μ h v) (ha : 1 < α) (hu : α ≤ 2) (hh : 0 < h)
    (hr : 0 ≤ R) (hm : 2 * μ.toMeasure.real univ ≤ R) : Ball h R v :=
  Setup.ball (α:=α) (c:=0) ⟨ha,hu,le_rfl,hh,hr,hm,by simp [cost]⟩ p

theorem Evolution.ball (s : Evolution α c h R μ v) : Ball h R v :=
  s.limit_cone.ball s.lower s.upper s.horizon s.rad s.mass

theorem Evolution.power_source (s : Evolution α c h R μ v) :
    Source α h (price α R * R) (reaction α v) :=
  (s.ball).source s.lower s.rad

theorem Evolution.power_space (s : Evolution α c h R μ v) (ht : t ∈ Ioc 0 h) :
    Integrable (fun x => v t x ^ α) ∧
      rate α v t ≤ price α R * R * weight α t := by
  unfold rate
  rw [← s.limit_cone.eq_power α ht]
  exact ⟨s.power_source.space t ht, s.power_source.mass t ht⟩

theorem Evolution.mild (s : Evolution α c h R μ v) (ht : t ∈ Ioc 0 h) (x : ℝ) :
    v t x = HeatStart.evolve μ t x -
      c * ∫ r in Ioo 0 t, ∫ y, heatKernel (t-r) (x-y) * v r y ^ α := by
  rw [s.fixed ht x]
  unfold step loss smoothed heat
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [s.limit_cone.eq_power α ⟨hr.1,hr.2.le.trans ht.2⟩]

theorem Evolution.clock (s : Evolution α c h R μ v) (ht : t ∈ Ioc 0 h) :
    IntegrableOn (rate α v) (Ioc 0 t) ∧
    (∫ r in Ioc 0 t, rate α v r) ≤
      price α R * R * (t ^ beta α / beta α) := by
  have e : rate α v =ᵐ[volume.restrict (Ioo 0 t)]
      fun r => ∫ y, reaction α v r y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    unfold rate
    rw [s.limit_cone.eq_power α ⟨hr.1,hr.2.le.trans ht.2⟩]
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_congr_ae e]
  exact ⟨(s.power_source.clock s.upper ht).1.congr e.symm,(s.power_source.clock s.upper ht).2⟩

theorem Evolution.loss_mass (s : Evolution α c h R μ v) (ht : t ∈ Ioc 0 h) :
    (∫ x, loss (reaction α v) t x) =
      ∫ r in Ioc 0 t, rate α v r := by
  rw [(s.power_source.swap s.upper ht).2,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [s.limit_cone.eq_power α ⟨hr.1,hr.2.le.trans ht.2⟩]
  rfl

theorem Evolution.balance (s : Evolution α c h R μ v) (ht : t ∈ Ioc 0 h) :
    (∫ x, v t x) + c * (∫ r in Ioc 0 t, rate α v r) =
      μ.toMeasure.real univ := by
  have e : v t = fun x => HeatStart.evolve μ t x -
      c * loss (reaction α v) t x := funext (s.fixed ht)
  rw [e,integral_sub (HeatStart.integrable μ ht.1)
    ((s.power_source.swap s.upper ht).1.const_mul c),integral_const_mul,
    s.loss_mass ht,sub_add_cancel,HeatStart.mass μ ht.1]

theorem Evolution.error_mass (s : Evolution α c h R μ v) (ht : t ∈ Ioc 0 h) :
    (∫ x, |v t x - HeatStart.evolve μ t x|) ≤
      c * (price α R * R * (t ^ beta α / beta α)) := by
  have e (x) : |v t x - HeatStart.evolve μ t x| =
      c * loss (reaction α v) t x := by
    rw [abs_of_nonpos (sub_nonpos.mpr (show v t x ≤ HeatStart.evolve μ t x from (s.limit_cone.range t ht x).2)),s.fixed ht x]
    unfold step heat
    ring
  simp_rw [e]
  rw [integral_const_mul,s.loss_mass ht]
  exact mul_le_mul_of_nonneg_left (s.clock ht).2 s.coeff

theorem Evolution.trace (s : Evolution α c h R μ v) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ x, v t x * f x) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  have l : Tendsto (fun t => c * (price α R * R * (t ^ beta α / beta α)) * ‖f‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hb := beta_pos s.upper
    have e : Continuous (fun t : ℝ => c * (price α R * R * (t ^ beta α / beta α)) * ‖f‖) :=
      (continuous_const.mul (continuous_const.mul
        ((Real.continuous_rpow_const hb.le).div_const _))).mul continuous_const
    simpa only [Real.zero_rpow hb.ne', zero_div,mul_zero,zero_mul] using
      (e.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  have z : Tendsto (fun t => (∫ x, v t x * f x) -
      ∫ x, HeatStart.evolve μ t x * f x) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Ioc_mem_nhdsGT s.horizon] with t ht
    exact (HeatStart.test_error f ((s.ball).slice t ht).integrable
      (HeatStart.integrable μ ht.1)).trans
        (mul_le_mul_of_nonneg_right (s.error_mass ht) (norm_nonneg _))
  simpa only [sub_add_cancel,zero_add] using z.add (HeatStart.weak_limit μ f)


theorem Setup.power_source (s : Setup α c h R μ) :
    Source α h (price α R * R) (reaction α (localFlow α c μ)) :=
  s.solved.power_source

theorem Setup.power_space (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) :
    Integrable (fun x => localFlow α c μ t x ^ α) ∧
      rate α (localFlow α c μ) t ≤ price α R * R * weight α t :=
  s.solved.power_space ht

theorem Setup.mild (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) (x : ℝ) :
    localFlow α c μ t x = HeatStart.evolve μ t x -
      c * ∫ r in Ioo 0 t, ∫ y, heatKernel (t-r) (x-y) * localFlow α c μ r y ^ α :=
  s.solved.mild ht x

theorem Setup.clock (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) :
    IntegrableOn (rate α (localFlow α c μ)) (Ioc 0 t) ∧
    (∫ r in Ioc 0 t, rate α (localFlow α c μ) r) ≤
      price α R * R * (t ^ beta α / beta α) :=
  s.solved.clock ht

theorem Setup.loss_mass (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) :
    (∫ x, loss (reaction α (localFlow α c μ)) t x) =
      ∫ r in Ioc 0 t, rate α (localFlow α c μ) r :=
  s.solved.loss_mass ht

theorem Setup.balance (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) :
    (∫ x, localFlow α c μ t x) + c * (∫ r in Ioc 0 t, rate α (localFlow α c μ) r) =
      μ.toMeasure.real univ :=
  s.solved.balance ht

theorem Setup.error_mass (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) :
    (∫ x, |localFlow α c μ t x - HeatStart.evolve μ t x|) ≤
      c * (price α R * R * (t ^ beta α / beta α)) :=
  s.solved.error_mass ht

theorem Setup.trace (s : Setup α c h R μ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ x, localFlow α c μ t x * f x) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂μ.toMeasure)) :=
  s.solved.trace f

end Unified.Theory01.PowerHeat
