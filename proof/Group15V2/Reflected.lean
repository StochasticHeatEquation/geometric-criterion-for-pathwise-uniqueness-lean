import Group15V2.Halfline

open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

def weight (H : Set ℝ) (d C : ℝ) (p q : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < q.1 ∧ q.1 < p.1 then
    Real.exp (-C*(p.1-q.1)) * killed H d (p.1-q.1) p.2 q.2 else 0)

def freeWeight (C : ℝ) (p q : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < q.1 ∧ q.1 < p.1 then
    Real.exp (-C*(p.1-q.1)) * heatKernel (p.1-q.1) (p.2-q.2) else 0)

def kernel (W : Plane → Plane → ℝ≥0∞) (p : Plane) : Measure Plane :=
  volume.withDensity (W p)

theorem weight_meas {H : Set ℝ} (hH : MeasurableSet H) (d C : ℝ) :
    Measurable (Function.uncurry (weight H d C)) := by
  have mk : Measurable (fun z : ℝ × ℝ => heatKernel z.1 z.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    fun_prop
  have m : Measurable (fun z : Plane × Plane =>
      killed H d (z.1.1-z.2.1) z.1.2 z.2.2) := by
    unfold killed
    refine Measurable.ite ((measurable_fst.snd hH).inter (measurable_snd.snd hH)) ?_ measurable_const
    exact (mk.comp (f:=fun z : Plane × Plane => (z.1.1-z.2.1,z.1.2-z.2.2)) (by fun_prop)).sub
      (mk.comp (f:=fun z : Plane × Plane => (z.1.1-z.2.1,2*d-z.1.2-z.2.2)) (by fun_prop))
  unfold Function.uncurry weight
  apply Measurable.ennreal_ofReal
  refine Measurable.ite ((measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_fst.fst)) ?_ measurable_const
  exact Measurable.mul (by fun_prop) m

theorem kernel_le {H : Set ℝ} {d : ℝ} (side : H = Ioi d ∨ H = Iio d)
    (C : ℝ) (p : Plane) : kernel (weight H d C) p ≤ kernel (freeWeight C) p := by
  apply withDensity_mono
  filter_upwards with q
  unfold weight freeWeight
  apply ENNReal.ofReal_le_ofReal
  split
  next h => exact mul_le_mul_of_nonneg_left (killed_bounds side (sub_pos.mpr h.2) _ _).2 (Real.exp_pos _).le
  next => exact le_rfl

/-- The start is supported on H for the intended application. -/
def start (H : Set ℝ) (d C : ℝ) (μ : Start) (p : Plane) : ℝ := by
  classical
  exact if p.2 ∈ H then Real.exp (-C*p.1) *
    (HeatStart.evolve μ p.1 p.2 - HeatStart.evolve μ p.1 (2*d-p.2)) else 0

theorem start_meas {H : Set ℝ} (hH : MeasurableSet H) (d C : ℝ) :
    Measurable (Function.uncurry (start H d C)) := by
  have m := joint_heat
  unfold Joint at m
  have r := m.comp (f:=fun z : Start × Plane => (z.1,z.2.1,2*d-z.2.2)) (by fun_prop)
  unfold Function.uncurry start
  exact Measurable.ite (measurable_snd.snd hH) (Measurable.mul (by fun_prop) (m.sub r)) measurable_const

theorem iter_joint {W : Plane → Plane → ℝ≥0∞}
    (mw : Measurable (Function.uncurry W)) (fin : ∀ p q, W p q < ∞)
    {a : Start → Profile} (ma : Measurable (Function.uncurry a)) (n ξ γ c C : ℝ)
    (j : ℕ) : Measurable (fun z : Start × Plane => iter (kernel W) (a z.1) n ξ γ c C j z.2) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    let G := fun z : (Start × Plane) × Plane =>
      gain univ n ξ γ c C z.2.2 (iter (kernel W) (a z.1.1) n ξ γ c C j z.2)
    have u := ih.comp (f:=fun z : (Start × Plane) × Plane => (z.1.1,z.2)) (by fun_prop)
    have mG : Measurable G := (measurable_const.mul u).sub (measurable_const.mul
      ((measurable_cutoff MeasurableSet.univ n ξ γ).comp (measurable_snd.snd.prodMk u)))
    have md := mw.comp (f:=fun z : (Start × Plane) × Plane => (z.1.2,z.2)) (by fun_prop)
    have meas := (md.ennreal_toReal.mul mG).stronglyMeasurable.integral_prod_right' (ν:=volume)
    change Measurable (fun z : Start × Plane => a z.1 z.2 +
      ∫ q, G (z,q) ∂kernel W z.2)
    refine Measurable.add ma ?_
    convert meas.measurable using 1
    funext z
    have m : Measurable (W z.2) := mw.comp (measurable_const.prodMk measurable_id)
    exact integral_withDensity_eq_integral_toReal_smul (μ:=volume) m (ae_of_all _ (fin z.2)) (fun q => G (z,q))

theorem joint_solution {H : Set ℝ} (hH : MeasurableSet H) (d n ξ γ c C : ℝ) :
    Measurable (fun z : Start × Plane =>
      value (kernel (weight H d C)) (start H d C z.1) n ξ γ c C z.2) :=
  Measurable.iSup (f:=fun j (z : Start × Plane) =>
    iter (kernel (weight H d C)) (start H d C z.1) n ξ γ c C j z.2)
    (iter_joint (weight_meas hH d C) (fun _ _ => ENNReal.ofReal_lt_top)
      (start_meas hH d C) n ξ γ c C)

/-- The image-method identity after removing damping yields interior
continuity, including times where the initial measure has atoms. -/
theorem inside {H : Set ℝ} (oh : IsOpen H) (d : ℝ) (μ : Start)
    (n ξ γ c : ℝ) (hn : 0 ≤ n) (hx : 0 < ξ) (hg : γ ∈ Icc (0:ℝ) 1)
    {u : Profile} (mu : Measurable u)
    (eq : ∀ t, 0 < t → ∀ x ∈ H, u (t,x) =
      HeatStart.evolve μ t x - HeatStart.evolve μ t (2*d-x) -
        c * (loss (fun r y => cutoff H n ξ γ y (u (r,y))) t x -
             loss (fun r y => cutoff H n ξ γ y (u (r,y))) t (2*d-x)))
    {t x : ℝ} (ht : 0 < t) (hxH : x ∈ H) : ContinuousAt u (t,x) := by
  let b := fun r y => cutoff H n ξ γ y (u (r,y))
  have hl (z : ℝ) := loss_continuous (b:=b) (n:=n) (M:=n^γ)
    ((measurable_cutoff oh.measurableSet n ξ γ).comp
      (f:=fun q : Plane => (q.2,u q)) (measurable_snd.prodMk mu))
    (fun r y => by
      have hb := cutoff_bounds H hn hx.le hg.1 hg.2 y (u (r,y))
      exact (abs_of_nonneg hb.1).trans_le hb.2) ht z
  let R : Plane → Plane := fun p => (p.1,2*d-p.2)
  have hr : ContinuousAt R (t,x) := by unfold R; fun_prop
  have a := (HeatStart.joint_continuous μ ht x).sub
    ((HeatStart.joint_continuous μ ht (2*d-x)).comp (f:=R) hr)
  have b' := (hl x).sub ((hl (2*d-x)).comp (f:=R) hr)
  apply (a.sub (b'.const_mul c)).congr
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (lt_mem_nhds ht),
    (continuous_snd.tendsto (t,x)).eventually (oh.mem_nhds hxH)] with p hp h
  exact (eq _ hp _ h).symm

theorem mass_via_full (p : Absorption.Scheme) (β : Start)
    {t : ℝ} (ht : 0 < t) (v : ℝ → ℝ) (mv : Measurable v)
    (pos : ∀ x, 0 ≤ v x) (dom : ∀ x, v x ≤ p.flow β t x) :
    Integrable v ∧ (∫ x, v x) ≤ β.toMeasure.real univ :=
  mass ht mv pos (fun x => (dom x).trans ((p.mild β).dominated ht x))

end Group15V2.Halfline
