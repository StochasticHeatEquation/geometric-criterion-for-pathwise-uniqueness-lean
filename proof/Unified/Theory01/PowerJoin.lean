import Unified.Theory01.PowerRestart

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

variable {a b : ℝ} {ν : Start}

theorem step_congr (α c : ℝ) (μ : Start)
    (eq : ∀ r ∈ Ioo 0 t, ∀ y, v r y = w r y) (x : ℝ) :
    step μ α c v t x = step μ α c w t x := by
  unfold step loss
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  unfold smoothed reaction
  simp_rw [eq r hr]

theorem Evolution.restrict (s : Evolution α c h R μ v) (ha : 0 < a) (ah : a ≤ h) :
    Evolution α c a R μ v :=
  ⟨s.lower,s.upper,s.coeff,ha,s.rad,s.mass,
    ⟨s.limit_cone.meas,fun r hr => s.limit_cone.range r ⟨hr.1,hr.2.trans ah⟩⟩,
    fun hr => s.fixed ⟨hr.1,hr.2.trans ah⟩⟩

theorem Evolution.tail (s : Evolution α c h R μ v) (ha : 0 < a) (hb : 0 < b)
    (ab : a+b ≤ h) (e : AtTime v a ν) : Evolution α c b R ν (shift a v) := by
  have ia : a ∈ Ioc 0 h := ⟨ha,by linarith⟩
  have mn := s.next_mass ia e
  have f (r) (hr : r ∈ Ioc 0 b) (y : ℝ) :
      shift a v r y = step ν α c (shift a v) r y := by
    have q : a+r ≤ h := by linarith [hr.2]
    exact (s.fixed ⟨add_pos ha hr.1,q⟩ y).trans
      (s.limit_cone.split_step s.upper s.power_source (s.fixed ia) ha hr.1 q e y)
  refine ⟨s.lower,s.upper,s.coeff,hb,s.rad,by linarith [s.mass],⟨?_,?_⟩,fun hr => f _ hr⟩
  · exact s.limit_cone.meas.comp (f:=fun p : ℝ × ℝ => (a+p.1,p.2)) (by fun_prop)
  · intro r hr y
    refine ⟨(s.limit_cone.range (a+r) ⟨add_pos ha hr.1,by linarith [hr.2]⟩ y).1,?_⟩
    rw [f r hr y]
    exact sub_le_self _ (mul_nonneg s.coeff
      (integral_nonneg (smoothed_nonneg (rx_pos _ _) _ _)))

def paste (a : ℝ) (v w : Field) : Field :=
  fun t x => if t ≤ a then v t x else w (t-a) x

theorem paste_meas (a : ℝ) (p : Measurable (Function.uncurry v))
    (q : Measurable (Function.uncurry w)) : Measurable (Function.uncurry (paste a v w)) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) p
    (q.comp (f:=fun z : ℝ × ℝ => (z.1-a,z.2)) (by fun_prop))

theorem Evolution.dominate (s : Evolution α c a R μ v) (e : AtTime v a ν)
    (ht : 0 < t) (x : ℝ) : heat ν t x ≤ heat μ (a+t) x := by
  have ia : a ∈ Ioc 0 a := ⟨s.horizon,le_rfl⟩
  have m : Measurable (v a) :=
    s.limit_cone.meas.comp (f:=fun y => (a,y)) (measurable_const.prodMk measurable_id)
  rw [e.evolve m (fun y => (s.limit_cone.range a ia y).1)]
  unfold heat
  rw [add_comm a t,← HeatStart.semigroup μ ht s.horizon]
  exact integral_mono (kernel_mul (s.local_solution.space a ia) ht x)
    (kernel_mul (HeatStart.integrable μ s.horizon) ht x)
    (fun y => mul_le_mul_of_nonneg_left (s.limit_cone.range a ia y).2 (heatKernel_nonneg _ _))

theorem Evolution.join (s : Evolution α c a R μ v) (e : AtTime v a ν)
    (u : Evolution α c b R ν w) : Evolution α c (a+b) R μ (paste a v w) := by
  have ha := s.horizon
  have hb := u.horizon
  have p : Cone μ (a+b) (paste a v w) := by
    refine ⟨paste_meas a s.limit_cone.meas u.limit_cone.meas,fun t ht x => ?_⟩
    unfold paste
    split
    · next q => exact s.limit_cone.range t ⟨ht.1,q⟩ x
    · next q =>
        have i : t-a ∈ Ioc 0 b := ⟨by linarith,by linarith [ht.2]⟩
        have z := s.dominate e i.1 x
        rw [show a+(t-a)=t by ring] at z
        exact ⟨(u.limit_cone.range _ i x).1, (u.limit_cone.range _ i x).2.trans z⟩
  have early (t : ℝ) (it : t ∈ Ioc 0 a) (x : ℝ) :
      paste a v w t x = step μ α c (paste a v w) t x := by
    rw [show paste a v w t x = v t x by simp [paste,it.2],s.fixed it x]
    apply step_congr
    intro r hr y
    simp [paste,hr.2.le.trans it.2]
  refine ⟨s.lower,s.upper,s.coeff,add_pos ha hb,s.rad,s.mass,p,?_⟩
  intro t ht x
  by_cases q : t ≤ a
  · exact early t ⟨ht.1,q⟩ x
  have i : t-a ∈ Ioc 0 b := ⟨by linarith,by linarith [ht.2]⟩
  have ea : AtTime (paste a v w) a ν := by simpa [AtTime,paste] using (show AtTime v a ν from e)
  have src := (p.ball s.lower s.upper (add_pos ha hb) s.rad s.mass).source s.lower s.rad
  have z := p.split_step s.upper src (early a ⟨ha,le_rfl⟩) ha i.1
    (by linarith [ht.2]) ea x
  rw [show a+(t-a)=t by ring] at z
  rw [z,show paste a v w t x = w (t-a) x by simp [paste,q],u.fixed i x]
  apply step_congr
  intro r hr y
  simp [shift,paste,not_le.mpr (lt_add_of_pos_right a hr.1)]


end Unified.Theory01.PowerHeat
