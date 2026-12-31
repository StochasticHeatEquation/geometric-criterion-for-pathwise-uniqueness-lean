import Unified.Local17.ScaledTime
/- Source replay 24c8b2aa ScaledComparison, with Local17's focus and exponent. -/

/- Use the pinned generator comparison on the transformed occupation law
and an actual evolution from the rescaled start. The two drivers need
not be related. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Resolve
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace Unified.Local17.Rescale
open Physical (focus)

variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {G : Filtration ℝ≥0 m'} [G.IsRightContinuous] [G.IsComplete Q]
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {μ : State}
    {u : Paths.Field Ω} {v : Paths.Field Δ} {s T k x l : ℝ} {p : Parameters}

theorem constantMoments (h : Evolution p P F (fun _ => μ) X u) : UniformMoments P u p.q := by
  obtain ⟨N,hN⟩ := exists_nat_ge (μ.mass:ℝ)
  exact h.uniform_moments (L:=N) (ae_of_all _ fun _ => hN)

theorem scaledComparison (hs : 0 < s) (bal : k*(p.a-p.j)=(3-p.a)/2)
    (h : Evolution p P F (fun _ => μ) X u)
    (d : Evolution p Q G (fun _ => focus s k x μ) Y v)
    (ht : 0 < T) (hl : 0 < l) (g : Probe) :
    |∫ t in Ioc (0:ℝ) T, Real.exp (-l*t) *
      (marginal P X (pull hs k x g).f (s*t) - marginal Q Y g.f t)| ≤
      Real.exp (-l*T)/l := by
  let U := (s*T).toNNReal
  let V := T.toNNReal
  have pu : 0 < U := Real.toNNReal_pos.mpr (mul_pos hs ht)
  have pv : 0 < V := Real.toNNReal_pos.mpr ht
  have pl := div_pos hl hs
  have mp := constantMoments h
  have mq := constantMoments d
  have q1 := p.hj.trans p.hjq.le
  have q2 := p.hqa.le.trans p.ha'
  obtain ⟨A,pa,ma⟩ := mp U pu
  obtain ⟨B,pb,mb⟩ := mq V pv
  have ep := occupation_envelope h.paths h.fixed pl.le q1 pa ma
  have eq := occupation_envelope d.paths d.fixed hl.le q1 pb mb
  have gp := rescaledGenerator hs x bal ep.reg (unrestrictedWidths h mp pu pl)
  have gq := d.tilt.generator d.paths d.fixed p.ha p.ha' p.hj p.hjq.le q2 mq pv hl
  have base : (P.map (fun _ => μ)).map (focus s k x) = Q.map (fun _ => focus s k x μ) := by
    rw [Measure.map_map (Physical.focus_meas _ _ _) measurable_const]
    simp [Function.comp_def]
  have eu : -(l/s)*(U:ℝ) = -l*T := by
    rw [show (U:ℝ) = s*T from Real.coe_toNNReal _ (mul_pos hs ht).le]
    field_simp
  have ev : (V:ℝ) = T := Real.coe_toNNReal _ ht.le
  rw [base,eu] at gp
  rw [ev] at gq
  let := rescaledFinite (P:=occupation P X U (l/s)) s k x
  let : IsProbabilityMeasure (P.map (X U)) :=
    (Measure.isProbabilityMeasure_map_iff (h.paths.adapted.measurable.aemeasurable)).mpr inferInstance
  let : IsProbabilityMeasure ((P.map (X U)).map (focus s k x)) :=
    (Measure.isProbabilityMeasure_map_iff (Physical.focus_meas _ _ _).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (Q.map (Y V)) :=
    (Measure.isProbabilityMeasure_map_iff (d.paths.adapted.measurable.aemeasurable)).mpr inferInstance
  have cmp := gp.compare gq (rescaledEnvelope hs k x ep) eq p.ha p.ha' p.hj p.hjq q2
    hl (Real.exp_pos _).le g
  have i := boundedDiscount ((marginal_measurable h.paths (pull hs k x g).pos).comp
    (show Measurable (fun t : ℝ => s*t) by fun_prop))
    (fun _ => marginal_bound h.paths (pull hs k x g).pos _) hl T
  have j := boundedDiscount (marginal_measurable d.paths g.pos) (marginal_bound d.paths g.pos) hl T
  simp only [Function.comp_apply] at i
  rw [show U = (s*T).toNNReal from rfl,scaledIntegral h.paths hs ht,
    marginalIntegral d.paths,ev,← integral_sub i j] at cmp
  simp_rw [mul_sub]
  exact cmp

theorem scaledMarginal (hs : 0 < s) (bal : k*(p.a-p.j)=(3-p.a)/2)
    (h : Evolution p P F (fun _ => μ) X u)
    (d : Evolution p Q G (fun _ => focus s k x μ) Y v)
    (t : ℝ≥0) :
    (P.map (X (s*(t:ℝ)).toNNReal)).map (focus s k x) = Q.map (Y t) := by
  rcases eq_or_ne t 0 with rfl|pt
  · rw [NNReal.coe_zero,mul_zero,Real.toNNReal_zero,
      Measure.map_congr h.paths.initial,Measure.map_congr d.paths.initial,
      Measure.map_map (Physical.focus_meas _ _ _) measurable_const]
    simp [Function.comp_def]
  apply laplace_ext
  intro f hf fi
  let g : Probe := ⟨f,hf,fi⟩
  let a := pull hs k x g
  have fm : Measurable (fun z => marginal P X a.f (s*z)) :=
    (marginal_measurable h.paths a.pos).comp (by fun_prop)
  have mEq := time_ext fm.aemeasurable (marginal_measurable d.paths g.pos).aemeasurable
    (fun z _ => marginal_bound h.paths a.pos (s*z)) (fun z _ => marginal_bound d.paths g.pos z)
    (fun z _ => speedRight h.paths hs a z) (fun z _ => marginal_right d.paths g.pos z)
    (fun _ ht _ => scaledComparison hs bal h d ht (by positivity) g) t
    (NNReal.coe_pos.mpr (pos_of_ne_zero pt))
  change g.result ((P.map (X (s*(t:ℝ)).toNNReal)).map (focus s k x)) = g.result (Q.map (Y t))
  rw [resultFocus hs]
  rw [marginal,marginal,Real.toNNReal_coe] at mEq
  exact mEq

end Unified.Local17.Rescale

#check Unified.Local17.Rescale.constantMoments
#print axioms Unified.Local17.Rescale.constantMoments
#check Unified.Local17.Rescale.scaledComparison
#print axioms Unified.Local17.Rescale.scaledComparison
#check Unified.Local17.Rescale.scaledMarginal
#print axioms Unified.Local17.Rescale.scaledMarginal
