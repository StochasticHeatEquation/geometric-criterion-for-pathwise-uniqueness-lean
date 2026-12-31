import L07DampBase
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.Damping07
open Unified Unified.Theory10 Unified.LinearInputs16 SHEUnified.R2
set_option maxHeartbeats 340000

variable {D : Option (ℝ × ℝ)} {l s t : ℝ≥0} {f : ℝ → ℝ} {C a : ℝ}


variable (D : Option (ℝ × ℝ)) (η : FiniteMeasure ℝ)

/-- The same spatial column as BandClosure.spread. -/
def column (l : ℝ≥0) (r x : ℝ) : ℝ :=
  ∫ y, stableKernel D (r-l) y x ∂η.toMeasure

def damp (l : ℝ≥0) (a r x : ℝ) : ℝ :=
  Real.exp (-a * (r-l)) * column D η l r x

lemma column_eq (l : ℝ≥0) (r : ℝ) :
    column D η l r = flow D η.toMeasure (fun _ => 1) (r-l) := by
  funext x
  simp only [flow,column,one_mul]

lemma column_meas (l : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => column D η l p.1 p.2) := by
  simp_rw [column_eq]
  exact (flow_meas D η.toMeasure (measurable_const (a:=(1:ℝ)))).comp
    ((measurable_fst.sub_const _).prodMk measurable_snd)

lemma column_int (h : l < t) : Integrable (column D η l t) volume := by
  rw [column_eq]
  exact flow_int D (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)) measurable_const (integrable_const _)

lemma column_read (h : l < t) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, column D η l t x * f x) = ∫ y, stableTest D t f (l,y) ∂η.toMeasure := by
  rw [column_eq]
  simpa only [one_mul] using flow_test D h measurable_const
    (integrable_const (μ:=η.toMeasure) (1:ℝ)) hf hb

lemma column_step (hls : l < s) (hst : s < t)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, column D η l s x * stableTest D t f (s,x)) =
      ∫ y, stableTest D t f (l,y) ∂η.toMeasure := by
  obtain ⟨m,b⟩ := stable_test_bound D t hf hb
  rw [column_read D η hls (f:=fun x => stableTest D t f (s,x))
    (m.comp measurable_prodMk_left) (fun x => b (s,x))]
  exact integral_congr_ae (ae_of_all _ fun y => test_comp D hls hst hf hb y)

lemma inner_time (_h : l < t) (a : ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    (fun r : ℝ => ∫ x, damp D η l a r x * stableTest D t f (r.toNNReal,x)) =ᵐ[
      volume.restrict (Ioc (l:ℝ) (t:ℝ))]
    fun r => Real.exp (-a * (r-l)) * (∫ y, stableTest D t f (l,y) ∂η.toMeasure) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr₀ : 0 ≤ r := l.val_nonneg.trans hr.1.le
  have h₁ : l < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hr.1
  have h₂ : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr₀).mpr hr.2
  have e := column_step D η h₁ h₂ hf hb
  rw [Real.coe_toNNReal _ hr₀] at e
  simp only [damp,mul_assoc,integral_const_mul,e]

/-- The outer time integral in the physical testing formula is finite. -/
theorem convolution_test_integrable (h : l < t) (a : ℝ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    IntegrableOn (fun r : ℝ => ∫ x, damp D η l a r x * stableTest D t f (r.toNNReal,x))
      (Ioc (l:ℝ) (t:ℝ)) := by
  let c := ∫ y, stableTest D t f (l,y) ∂η.toMeasure
  have hc : Continuous (fun r : ℝ => Real.exp (-a * (r-l)) * c) := by fun_prop
  exact (hc.integrableOn_Icc (μ:=volume) (a:=(l:ℝ)) (b:=(t:ℝ)) |>.mono_set Ioc_subset_Icc_self).congr
    (inner_time D η h a hf hb).symm

theorem damping_test (h : l < t) (a : ℝ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, damp D η l a t x * f x) +
      a * (∫ r in Ioc (l:ℝ) (t:ℝ),
        ∫ x, damp D η l a r x * stableTest D t f (r.toNNReal,x)) =
      ∫ x, column D η l t x * f x := by
  rw [integral_congr_ae (inner_time D η h a hf hb)]
  simp only [damp,mul_assoc,integral_const_mul,column_read D η h hf hb]
  exact exp_integral (NNReal.coe_le_coe.mpr h.le) a _

/-- The state at emission uses the mass directly, separately from the open column. -/
def read (l t : ℝ≥0) (a : ℝ) (f : ℝ → ℝ) :=
  if l = t then ∫ y, f y ∂η.toMeasure else ∫ x, damp D η l a t x * f x

theorem read_damping (h : l ≤ t) (a : ℝ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    read D η l t a f +
      a * (∫ r in Ioc (l:ℝ) (t:ℝ),
        ∫ x, damp D η l a r x * stableTest D t f (r.toNNReal,x)) =
      if l = t then ∫ y, f y ∂η.toMeasure else ∫ y, stableTest D t f (l,y) ∂η.toMeasure := by
  rcases h.eq_or_lt with rfl|h
  · simp [read]
  rw [read,ite_eq_right h.ne,ite_eq_right h.ne,damping_test D η h a hf hb,
    column_read D η h hf hb]

theorem emission (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ y, stableTest D t f (t,y) ∂η.toMeasure) =
      ∫ y in spatialDomain D, f y ∂η.toMeasure := by
  simp_rw [stable_test_identity]
  exact integral_indicator (spatialDomain_meas D)

end Unified.Theory11.Damping07

#print axioms Unified.Theory11.Damping07.damping_test
#print axioms Unified.Theory11.Damping07.convolution_test_integrable
#print axioms Unified.Theory11.Damping07.read_damping
#print axioms Unified.Theory11.Damping07.emission
