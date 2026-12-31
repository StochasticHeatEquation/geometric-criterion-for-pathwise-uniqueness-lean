import Unified.DotTakeover.Halfline.HalflinePulseDamp
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
variable (H : Set ℝ) (d : ℝ) (p : Scheme) (μ : FiniteMeasure ℝ)
def markedSeed (M : Tape) (u : Driven.Profile) (z : Plane) :=
  start H d p.C μ z +
    ∫ a : Point, Real.exp (-p.C*(z.1-a.1))*killed H d (z.1-a.1) z.2 a.2.1 *
      (Ioi (0:ℝ≥0)).indicator (fun _ => strength p u a) a.1 ∂(M : Measure Point)

theorem marked_seed_meas (mh : MeasurableSet H) {U : Tape → Driven.Profile} (hm : JointMeas U) :
    Measurable (fun z : Tape × Plane => markedSeed H d p μ z.1 (U z.1) z.2) := by
  have hb : Measurable (fun w : (Tape × Plane) × Point => strength p (U w.1.1) w.2) := by
    unfold strength
    apply Measurable.mul _ (measurable_snd.snd.snd.max measurable_const)
    exact (measurable_cutoff p.support p.n p.ξ p.γ).comp
      (f:=fun w : (Tape × Plane) × Point => (w.2.2.1,U w.1.1 w.2.1 w.2.2.1))
      ((by fun_prop : Measurable (fun w : (Tape × Plane) × Point => w.2.2.1)).prodMk
        (hm.comp (f:=fun w : (Tape × Plane) × Point => (w.1.1,(w.2.1:ℝ),w.2.2.1)) (by fun_prop)))
  have hk := km mh d
    (u:=fun w : (Tape × Plane) × Point => w.1.2.1 - w.2.1)
    (x:=fun w => w.1.2.2) (y:=fun w => w.2.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
  have he : Measurable (fun w : (Tape × Plane) × Point => Real.exp (-p.C*(w.1.2.1-w.2.1))) := by fun_prop
  have hi := integral_tape (R:=fun z : Tape × Plane => z.1) measurable_fst
    ((he.mul hk).mul (hb.indicator ((show Measurable (fun w : (Tape × Plane) × Point => w.2.1) by fun_prop)
      (measurableSet_Ioi (a:=0)))))
  exact ((start_meas mh d p.C).comp (f:=fun z : Tape × Plane => (μ,z.2))
    (measurable_const.prodMk measurable_snd)).add hi

def killedIter : ℕ → Tape → Driven.Profile
  | 0 => fun _ _ _ => 0
  | n+1 => fun M t x =>
    step (kernel (weight H d p.C) (t,x)) univ p.n p.ξ p.γ p.c p.C
      (markedSeed H d p μ M (killedIter n M) (t,x)) (Function.uncurry (killedIter n M))

theorem killed_iter_meas (mh : MeasurableSet H) (j : ℕ) :
    JointMeas (killedIter H d p μ j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    let G := fun z : (Tape × Plane) × Plane =>
      gain univ p.n p.ξ p.γ p.c p.C z.2.2 (killedIter H d p μ j z.1.1 z.2.1 z.2.2)
    have u := ih.comp (f:=fun z : (Tape × Plane) × Plane => (z.1.1,z.2)) (by fun_prop)
    have mG : Measurable G := (measurable_const.mul u).sub (measurable_const.mul
      ((measurable_cutoff MeasurableSet.univ p.n p.ξ p.γ).comp (measurable_snd.snd.prodMk u)))
    have md := (weight_meas mh d p.C).comp (f:=fun z : (Tape × Plane) × Plane => (z.1.2,z.2)) (by fun_prop)
    have meas := (md.ennreal_toReal.mul mG).stronglyMeasurable.integral_prod_right' (ν:=volume)
    change Measurable (fun z : Tape × Plane => markedSeed H d p μ z.1 (killedIter H d p μ j z.1) z.2 +
      ∫ q, G (z,q) ∂kernel (weight H d p.C) z.2)
    refine Measurable.add (marked_seed_meas H d p μ mh ih) ?_
    convert meas.measurable using 1
    funext z
    have m : Measurable (weight H d p.C z.2) :=
      (weight_meas mh d p.C).comp (measurable_const.prodMk measurable_id)
    exact integral_withDensity_eq_integral_toReal_smul (μ:=volume) m
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun q => G (z,q))

def killedField (M : Tape) (t x : ℝ) :=
  ⨆ n, killedIter H d p μ n M t x

theorem killed_field_meas (mh : MeasurableSet H) : JointMeas (killedField H d p μ) :=
  Measurable.iSup (f:=fun n (z : Tape × ℝ × ℝ) => killedIter H d p μ n z.1 z.2.1 z.2.2)
    (killed_iter_meas H d p μ mh)

#print axioms marked_seed_meas
#print axioms killed_iter_meas
#print axioms killed_field_meas
end SHEClosed.Actual.Takeover.Halfline
