import Unified.Local18.TiltPast

/-! Product integrability of the exponential source and a conditional
balance with the integrated drift on the sample side. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt
variable {a j r : ℝ} {s t : ℝ≥0} {f : Probe} {ξ : Ω → FM} {B : Set Ω}

open Unified.Resolve.Occup

omit m in
theorem obs_nonneg (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (f : Probe) (r v : ℝ) (ω : Ω) : 0 ≤ obsRate X u a j f r v ω :=
  mul_nonneg ((f.flow _).positive _) (price_nonneg ..)

omit [IsProbabilityMeasure P] in
theorem obs_integrable (h : RandomPaths P F a ξ X u) (hi : PriceInt P u a j f r t) :
    Integrable (Function.uncurry (obsRate X u a j f r)) (joint P t) := by
  have hme := (f.flow_test_meas.comp (((measurable_const (a := r)).sub measurable_fst).prodMk
    (meas_read h))).mul ((price_meas h.predictable a j f r).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd))
  have m : AEStronglyMeasurable (Function.uncurry (obsRate X u a j f r)) (joint P t) := by
    refine hme.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (version_spec h).2] with z hz
    dsimp only [Function.uncurry,Function.comp_apply,obsRate,Occup.read]
    rw [hz]
    rfl
  refine hi.mono' m ?_
  filter_upwards with z
  change ‖obsRate X u a j f r z.1 z.2‖ ≤ _
  rw [Real.norm_of_nonneg (obs_nonneg ..)]
  exact mul_le_of_le_one_left (price_nonneg ..) ((f.flow _).bound _)

theorem drift_balance (he : TiltEquation P F X u a j) (h : RandomPaths P F a ξ X u)
    (hi : PriceInt P u a j f r t) (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ ω in B, (∫ v in Ioc (s:ℝ) (t:ℝ), obsRate X u a j f r v ω) ∂P := by
  have sub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have hx := (obs_integrable h hi).mono_measure (Measure.prod_mono
    (Measure.restrict_mono sub le_rfl) (show P.restrict B ≤ P from Measure.restrict_le_self))
  rw [event_balance he h hi hst ht hb,integral_integral_swap hx]

variable [F.IsComplete P] [F.IsRightContinuous] {p : Parameters}

theorem true_price (h : Evolution p P F (fun _ => μ) X u) (f : Probe)
    (ht : (t:ℝ) < r) : PriceInt P u p.a p.j f r t := by
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass:ℝ)
  have hb : Resolve.Bounded (fun _ => μ) P L := ae_of_all _ fun _ => hL.le
  exact price_integrable h.paths p.ha p.hj p.hjq.le (h.uniform_moments hb) f ht

theorem source_integrable (h : Evolution p P F (fun _ => μ) X u) (f : Probe)
    (ht : (t:ℝ) < r) :
    Integrable (fun z : (ℝ × Ω) × ℝ =>
      (f.flow (r-(z.1.1.toNNReal:ℝ))).f z.2 ^ p.a *
        (u z.1.1.toNNReal z.1.2 z.2 : ℝ)^p.j) ((joint P t).prod volume) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass:ℝ)
  have hb : Resolve.Bounded (fun _ => μ) P L := ae_of_all _ fun _ => hL.le
  obtain ⟨w,hw,hi,hw0,hw'⟩ := Source.band f p.ha (sub_pos.mpr ht) (sub_le_self r t.2)
  have hd := Source.dom h.paths p.hj p.hjq.le (h.uniform_moments hb) t hw hi hw0
  have hm := f.flow_cont.measurable.comp (show Measurable
    (fun z : (ℝ × Ω) × ℝ => (r-(z.1.1.toNNReal : ℝ),z.2)) by fun_prop)
  refine hd.mono_nonneg (((hm.pow_const p.a).mul
    ((Source.meas_field h.paths).pow_const p.j)).aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg ((f.flow _).pos _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))] with z hz
  exact mul_le_mul_of_nonneg_right (hw' _ ⟨sub_le_sub_left
    (NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hz.2)) _,sub_le_self _ (NNReal.coe_nonneg _)⟩ _)
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

end Unified.Local18
