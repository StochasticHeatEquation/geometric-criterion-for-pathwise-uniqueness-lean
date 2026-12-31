import Unified.Theory01.PowerSplit

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

variable {a : ℝ} {ν : Start}

/-- An actual finite measure with the prescribed Lebesgue density. -/
def AtTime (v : Field) (a : ℝ) (ν : Start) : Prop :=
  ν.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (v a y))

theorem state_exists (p : Integrable (v a)) (q : ∀ y, 0 ≤ v a y) :
    ∃ ν : Start, AtTime v a ν := by
  have finite : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (v a y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal p (ae_of_all _ q)]
    exact ENNReal.ofReal_lt_top
  exact ⟨⟨_,finite⟩,rfl⟩

theorem AtTime.mass (e : AtTime v a ν) (p : Integrable (v a)) (q : ∀ y, 0 ≤ v a y) :
    ν.toMeasure.real univ = ∫ y, v a y := by
  unfold Measure.real
  rw [e,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal p (ae_of_all _ q),
    ENNReal.toReal_ofReal (integral_nonneg q)]

theorem AtTime.evolve (e : AtTime v a ν) (p : Measurable (v a)) (q : ∀ y, 0 ≤ v a y)
    (t x : ℝ) : heat ν t x = ∫ y, heatKernel t (x-y) * v a y := by
  unfold heat HeatStart.evolve
  rw [e,integral_withDensity_eq_integral_toReal_smul p.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (q _),smul_eq_mul,mul_comm]

theorem Evolution.next_mass (s : Evolution α c h R μ v) (ha : a ∈ Ioc 0 h)
    (e : AtTime v a ν) : ν.toMeasure.real univ ≤ μ.toMeasure.real univ := by
  have i := s.local_solution.space a ha
  rw [e.mass i (fun y => (s.limit_cone.range a ha y).1),← HeatStart.mass μ ha.1]
  exact integral_mono i (HeatStart.integrable μ ha.1) (fun y => (s.limit_cone.range a ha y).2)

theorem Cone.split_step (p : Cone μ h v) (hu : α ≤ 2)
    (src : Source α h A (reaction α v)) (eq : ∀ y, v a y = step μ α c v a y) (ha : 0 < a) (ht : 0 < t) (q : a+t ≤ h)
    (e : AtTime v a ν) (x : ℝ) :
    step μ α c v (a+t) x = step ν α c (shift a v) t x := by
  have ia : a ∈ Ioc 0 h := ⟨ha,by linarith⟩
  have m : Measurable (v a) :=
    p.meas.comp (f:=fun y => (a,y)) (measurable_const.prodMk measurable_id)
  have b := src.split hu ha ht q x
  change step μ α c v (a+t) x = heat ν t x - c * loss (shift a (reaction α v)) t x
  rw [e.evolve m (fun y => (p.range a ia y).1)]
  simp_rw [eq]
  unfold step heat
  simp_rw [mul_sub,mul_left_comm (heatKernel t _) c]
  rw [integral_sub (kernel_mul (HeatStart.integrable μ ha) ht x)
    ((kernel_mul (src.swap hu ia).1 ht x).const_mul c),
    integral_const_mul,HeatStart.semigroup μ ht ha,add_comm t a,b]
  ring

theorem Setup.next_mass (s : Setup α c h R μ) (ha : a ∈ Ioc 0 h)
    (e : AtTime (localFlow α c μ) a ν) : ν.toMeasure.real univ ≤ μ.toMeasure.real univ :=
  s.solved.next_mass ha e

theorem Setup.shift_step (s : Setup α c h R μ) (ha : 0 < a) (ht : 0 < t) (q : a+t ≤ h)
    (e : AtTime (localFlow α c μ) a ν) (x : ℝ) :
    shift a (localFlow α c μ) t x = step ν α c (shift a (localFlow α c μ)) t x :=
  (s.fixed ⟨add_pos ha ht,q⟩ x).trans
    (s.limit_cone.split_step s.upper s.power_source (s.fixed ⟨ha,by linarith⟩) ha ht q e x)

theorem Setup.restart (s : Setup α c h R μ) (ha : 0 < a) (ah : a < h)
    (e : AtTime (localFlow α c μ) a ν) (ht : 0 < t) (q : a+t ≤ h) (x : ℝ) :
    localFlow α c μ (a+t) x = localFlow α c ν t x := by
  have mn := s.next_mass ⟨ha,ah.le⟩ e
  have z : Setup α c (h-a) R ν := ⟨s.lower,s.upper,s.coeff,sub_pos.mpr ah,s.rad,
    (mul_le_mul_of_nonneg_left mn (by norm_num : (0:ℝ) ≤ 2)).trans s.mass,
    (cost_mono s.lower s.upper s.coeff s.rad ⟨sub_pos.mpr ah,by linarith⟩).trans s.small⟩
  have f (r) (hr : r ∈ Ioc 0 (h-a)) (y : ℝ) :=
    s.shift_step ha hr.1 (by linarith [hr.2]) e y
  refine z.unique (v:=shift a (localFlow α c μ)) ⟨?_,?_⟩ f ⟨ht,by linarith⟩ x
  · exact s.limit_cone.meas.comp (f:=fun p : ℝ × ℝ => (a+p.1,p.2)) (by fun_prop)
  · intro r hr y
    refine ⟨(s.limit_cone.range (a+r) ⟨add_pos ha hr.1,by linarith [hr.2]⟩ y).1,?_⟩
    rw [f r hr y]
    exact sub_le_self _ (mul_nonneg s.coeff
      (integral_nonneg (smoothed_nonneg (rx_pos _ _) _ _)))

theorem Setup.restart_exists (s : Setup α c h R μ) (ha : 0 < a) (ah : a < h) :
    ∃ ν : Start, AtTime (localFlow α c μ) a ν ∧ ν.toMeasure.real univ ≤ μ.toMeasure.real univ ∧
      ∀ t : ℝ, 0 < t → a+t ≤ h → ∀ x, localFlow α c μ (a+t) x = localFlow α c ν t x := by
  have ia : a ∈ Ioc 0 h := ⟨ha,ah.le⟩
  obtain ⟨ν,e⟩ := state_exists (v:=localFlow α c μ) (a:=a)
    (s.local_solution.space a ia) (fun y => (s.limit_cone.range a ia y).1)
  exact ⟨ν,e,s.next_mass ia e,fun _ ht q => s.restart ha ah e ht q⟩


end Unified.Theory01.PowerHeat
