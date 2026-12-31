import Unified.Local18.DriftRate

/-! Equality of the actual extended clock to the real integrated
price. Only a fixed cut s is used in each almost-sure equality. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def testDrift (X : Paths.Process Ω) (u : Paths.Field Ω) (α j : ℝ)
    (a b R : ℝ) (n : ℕ) {l : ℝ} (hl : 0 < l) (s : ℝ≥0) (ω : Ω) :=
  ∫ v in Ioc (startAt n:ℝ) (stepIndex n s:ℝ),
    obsRate X u α j (testWindow a b R n hl) (windowPole n) v ω

theorem drift_space {s : ℝ≥0} {r : ℝ} {f : Probe}
    (hi : Integrable (fun z : (ℝ × Ω) × ℝ => rateSpace u p f r z.1.1 z.1.2 z.2)
      ((joint P s).prod volume)) :
    ∀ᵐ ω ∂P, ∀ᵐ v ∂times s, Integrable (rateSpace u p f r v ω) := by
  have he : ∀ᵐ z ∂joint P s, Integrable (rateSpace u p f r z.1 z.2) := hi.prod_right_ae
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)

theorem rate_sub (n : ℕ) (s : ℝ≥0) :
    volume.restrict (Ioc (startAt n:ℝ) (stepIndex n s:ℝ)) ≤ times (stepIndex n s) :=
  Measure.restrict_mono (Ioc_subset_Ioc_left (startAt n).coe_nonneg) le_rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem drift_integrable (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n / 2) :
    Integrable (testDrift X u p.a p.j a b R n hl s) P :=
  ((obs_integrable h.paths (true_price h (testWindow a b R n hl) (pole_cut n hs))).mono_measure
    (Measure.prod_mono (rate_sub n s) le_rfl)).integral_prod_right

theorem drift_identity (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n / 2) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (testDrift X u p.a p.j a b R n hl s ω) =
      ENNReal.ofReal (l^p.a) * windowDrift X u a b R p.a p.j n l s ω := by
  let f := testWindow a b R n hl
  have ha := drift_space (p := p) (f := f) (r := windowPole n) (u := u)
    (source_integrable h f (pole_cut n hs))
  have hb := (obs_integrable h.paths (true_price h f (pole_cut n hs))).prod_left_ae
  have mp : MeasurePreserving (fun v : ℝ => 1-stepTime n+v) (times s)
      (volume.restrict (Ioc (startAt n:ℝ) (stepIndex n s:ℝ))) := by
    rw [start_real,(index_early n hs).1]
    exact translation _ _
  have emb : MeasurableEmbedding (fun v : ℝ => 1-stepTime n+v) :=
    (Homeomorph.addLeft (1-stepTime n)).measurableEmbedding
  filter_upwards [ha,hb] with ω hi hj
  have hi' := mp.quasiMeasurePreserving.ae (ae_mono (rate_sub n s) hi)
  have pos : 0 ≤ᵐ[volume.restrict (Ioc (startAt n:ℝ) (stepIndex n s:ℝ))]
      fun v => obsRate X u p.a p.j f (windowPole n) v ω :=
    ae_of_all _ fun _ => obs_nonneg ..
  have iv : IntegrableOn (fun v => obsRate X u p.a p.j (testWindow a b R n hl) (windowPole n) v ω)
      (Ioc (startAt n:ℝ) (stepIndex n s:ℝ)) := hj.mono_measure (rate_sub n s)
  unfold testDrift
  rw [ofReal_integral_eq_lintegral_ofReal iv pos,
    ← mp.lintegral_comp_emb emb,windowDrift,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hi',ae_restrict_mem measurableSet_Ioc] with v hv hvs
  exact rate_at_cut X u p a b R n hl (Ioc_subset_Ioc_right hs hvs) ω hv

omit m in
theorem test_drift_nonneg (X : Paths.Process Ω) (u : Paths.Field Ω) (α j a b R : ℝ)
    (n : ℕ) (hl : 0 < l) (s : ℝ≥0) (ω : Ω) :
    0 ≤ testDrift X u α j a b R n hl s ω := integral_nonneg fun _ => obs_nonneg ..

end Unified.Local18
