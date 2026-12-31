import Unified.Theory01.PowerMass

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

theorem Evolution.spacetime (s : Evolution α c h R μ v) :
    Integrable (fun z : ℝ × ℝ => v z.1 z.2 ^ α)
      ((volume.restrict (Ioc 0 h)).prod volume) := by
  apply (integrable_prod_iff
    (s.limit_cone.meas.pow_const α).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using (s.power_space hr).1
  · refine (s.clock ⟨s.horizon,le_rfl⟩).1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold rate
    apply integral_congr_ae
    exact ae_of_all _ fun y =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (s.limit_cone.range r hr y).1 α)).symm

structure LocalLaw (α c h : ℝ) (μ : Start) (v : Field) : Prop where
  cone : Cone μ h v
  space : ∀ t ∈ Ioc 0 h, Integrable (v t)
  power : Integrable (fun z : ℝ × ℝ => v z.1 z.2 ^ α)
    ((volume.restrict (Ioc 0 h)).prod volume)
  clock : IntegrableOn (rate α v) (Ioc 0 h)
  inner : ∀ t ∈ Ioc 0 h, ∀ x, ∀ r ∈ Ioo 0 t,
    Integrable (fun y => heatKernel (t-r) (x-y) * v r y ^ α)
  outer : ∀ t ∈ Ioc 0 h, ∀ x, IntegrableOn
    (fun r => ∫ y, heatKernel (t-r) (x-y) * v r y ^ α) (Ioo 0 t)
  equation : ∀ t ∈ Ioc 0 h, ∀ x, v t x = HeatStart.evolve μ t x -
    c * ∫ r in Ioo 0 t, ∫ y, heatKernel (t-r) (x-y) * v r y ^ α
  mass : ∀ t ∈ Ioc 0 h, (∫ x, v t x) + c * (∫ r in Ioc 0 t, rate α v r) =
    μ.toMeasure.real univ
  trace : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun t => ∫ x, v t x * f x) (𝓝[>] 0)
    (𝓝 (∫ x, f x ∂μ.toMeasure))

theorem Evolution.local_solution (s : Evolution α c h R μ v) : LocalLaw α c h μ v := by
  refine ⟨s.limit_cone,fun _ ht => ((s.ball).slice _ ht).integrable,
    s.spacetime, (s.clock ⟨s.horizon,le_rfl⟩).1,?_,?_,fun _ ht => s.mild ht,
    fun _ ht => s.balance ht,s.trace⟩
  · intro t ht x r hr
    have i := s.power_source.inner ht.2 x hr
    rw [s.limit_cone.eq_power α ⟨hr.1,hr.2.le.trans ht.2⟩] at i
    exact i
  · intro t ht x
    refine (s.power_source.outer s.upper ht x).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    unfold smoothed
    rw [s.limit_cone.eq_power α ⟨hr.1,hr.2.le.trans ht.2⟩]


theorem Setup.spacetime (s : Setup α c h R μ) :
    Integrable (fun z : ℝ × ℝ => localFlow α c μ z.1 z.2 ^ α)
      ((volume.restrict (Ioc 0 h)).prod volume) :=
  s.solved.spacetime

theorem Setup.local_solution (s : Setup α c h R μ) : LocalLaw α c h μ (localFlow α c μ) :=
  s.solved.local_solution

theorem uniform_setup (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) {M : ℝ} (hm : 0 ≤ M) :
    ∃ h : ℝ, 0 < h ∧ ∀ μ : Start, μ.toMeasure.real univ ≤ M → Setup α c h (radius M) μ := by
  obtain ⟨h,hp,hs⟩ := exists_horizon hu c (radius M)
  refine ⟨h,hp,fun μ e => ⟨ha,hu,hc,hp,?_,?_,hs.le⟩⟩ <;> unfold radius <;> linarith

theorem uniform_flow (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) {M : ℝ} (hm : 0 ≤ M) :
    ∃ h : ℝ, 0 < h ∧ Joint (localFlow α c) ∧
      ∀ μ : Start, μ.toMeasure.real univ ≤ M → LocalLaw α c h μ (localFlow α c μ) := by
  obtain ⟨h,hp,s⟩ := uniform_setup ha hu hc hm
  exact ⟨h,hp,local_joint α c,fun μ e => (s μ e).local_solution⟩

theorem free (ha : 1 < α) (hu : α ≤ 2) (hh : 0 < h) (μ : Start) :
    LocalLaw α 0 h μ (localFlow α 0 μ) ∧
      ∀ t ∈ Ioc 0 h, ∀ x, localFlow α 0 μ t x = HeatStart.evolve μ t x := by
  have s : Setup α 0 h (2 * μ.toMeasure.real univ) μ :=
    ⟨ha,hu,le_rfl,hh,mul_nonneg (by norm_num) measureReal_nonneg,le_rfl,by simp [cost]⟩
  refine ⟨s.local_solution,fun t ht x => ?_⟩
  rw [s.mild ht x,zero_mul,sub_zero]

end Unified.Theory01.PowerHeat
