import L07DampPulse
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.Damping07
open Unified Unified.Theory10 Unified.LinearInputs16 SHEUnified.R2 Unified.Couple.Lip
open scoped Unified.Conv
set_option maxHeartbeats 460000
variable (D : Option (ℝ × ℝ)) (η : FiniteMeasure ℝ) {a C : ℝ} {f : ℝ → ℝ}

/-- The physical vector integrand, using precisely the atom consumed by L43. -/
def vector (l T : ℝ≥0) (a : ℝ) (q : ℝ × ℝ) : Conv.Space :=
  field D η l a q • (stableHeat D).atom T q.1.toNNReal q.2

theorem vector_int (l T : ℝ≥0) (ha : 0 ≤ a) :
    Integrable (vector D η l T a) (Clock.spaceTime T) := by
  have hm : Measurable (vector D η l T a) :=
    (field_meas D η l a).smul (((stableHeat D).meas T).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd))
  refine ((field_int D η l T ha).norm.mul_const (heatNorm T)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [vector,norm_smul]
  exact mul_le_mul_of_nonneg_left ((stableHeat D).le q.2
    (show 0 ≤ q.1.toNNReal from bot_le) (by simp)) (norm_nonneg _)

lemma clock_cut {T : ℝ≥0} {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ T) :
    (Clock.spaceTime T).restrict (Prod.fst ⁻¹' Ioo (0:ℝ) r) =
      Clock.spaceTime r.toNNReal := by
  rw [Conv.spaceTime_eq T,Measure.restrict_restrict_of_subset
    (show (Prod.fst ⁻¹' Ioo (0:ℝ) r : Set (ℝ × ℝ)) ⊆ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)
      from fun q h => ⟨h.1,h.2.le.trans hr⟩),Clock.spaceTime,Real.coe_toNNReal _ h0]
  conv_rhs => rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext
  simp

theorem vector_action (l T : ℝ≥0) (ha : 0 ≤ a) :
    ⇑(∫ q, vector D η l T a q ∂Clock.spaceTime T) =ᵐ[Clock.spaceTime T]
      action D η l a := by
  let _ : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  let V := fun z : (ℝ × ℝ) × ℝ × ℝ =>
    field D η l a z.1 * (if (z.1.1.toNNReal:ℝ) < z.2.1 ∧ z.2.1 < (T:ℝ)
      then stableKernel D (z.2.1 - (z.1.1.toNNReal:ℝ)) z.1.2 z.2.2 else 0)
  have mt : Measurable (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1.toNNReal:ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst.fst.real_toNNReal
  have hm : Measurable V :=
    ((field_meas D η l a).comp measurable_fst).mul (Measurable.ite
      ((measurableSet_lt mt measurable_snd.fst).inter
        (measurableSet_lt measurable_snd.fst measurable_const))
      ((stableKernel_joint D).comp (((measurable_snd.fst.sub mt).prodMk
        measurable_fst.snd).prodMk measurable_snd.snd)) measurable_const)
  have he (q : ℝ × ℝ) : (fun p => V (q,p)) =ᵐ[volume] ⇑(vector D η l T a q) := by
    filter_upwards [Lp.coeFn_smul (field D η l a q) ((stableHeat D).atom T q.1.toNNReal q.2),
      stable_heat_kernel D T q.1.toNNReal q.2] with p hs hk
    unfold vector
    rw [hs,Pi.smul_apply,smul_eq_mul,hk]
  have ev := Parametric.integral_ae (vector_int D η l T ha) hm he
  have pos : ∀ᵐ q ∂Clock.spaceTime T, 0 < q.1 := by
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with q h
    exact h.1
  filter_upwards [ae_mono (Unified.LinearInputs16.time_le T) ev,cutoff_ae T,pos] with p ep hp h0
  rw [← ep,action,← clock_cut h0.le hp.le,
    ← integral_indicator (measurableSet_Ioo.preimage measurable_fst)]
  apply integral_congr_ae
  filter_upwards [pos] with q hq
  by_cases h : q.1 < p.1
  · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioo (0:ℝ) p.1 from ⟨hq,h⟩)]
    simp only [V,Real.coe_toNNReal _ hq.le,ite_eq_left (And.intro h hp)]
  rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' Ioo (0:ℝ) p.1 from fun e => h e.2)]
  simp [V,h]

theorem single_vector (l T : ℝ≥0) (ha : 0 ≤ a) :
    ∀ᵐ p ∂Clock.spaceTime T, field D η l a p +
      a * (∫ q, vector D η l T a q ∂Clock.spaceTime T) p =
        BandClosure.pulse (stableHeat D) T (l:WithTop ℝ≥0) η p := by
  filter_upwards [vector_action D η l T ha,pulse_damping D η l T ha] with p hp hh
  rwa [hp]

/-- Genuine equality in the original space, with the damped representative
    identified on the entire clock. -/
theorem single_space (l T : ℝ≥0) (ha : 0 ≤ a) :
    ∃ G : Conv.Space, ⇑G =ᵐ[Clock.spaceTime T] field D η l a ∧
      G + a • (∫ q, vector D η l T a q ∂Clock.spaceTime T) =
        BandClosure.pulse (stableHeat D) T (l:WithTop ℝ≥0) η := by
  let B := BandClosure.pulse (stableHeat D) T (l:WithTop ℝ≥0) η
  let H := ∫ q, vector D η l T a q ∂Clock.spaceTime T
  refine ⟨B - a • H,?_,sub_add_cancel _ _⟩
  filter_upwards [single_vector D η l T ha,
    ae_mono (Unified.LinearInputs16.time_le T) (Lp.coeFn_sub B (a • H)),
    ae_mono (Unified.LinearInputs16.time_le T) (Lp.coeFn_smul a H)] with p hp hs hm
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul]
  exact sub_eq_iff_eq_add.mpr hp.symm

/-- The direct state for the canonical test restricts to the domain at emission.
    The alternative full direct measure is handled by test_clock. -/
def receipt (l t : ℝ≥0) (a : ℝ) (f : ℝ → ℝ) :=
  if l = t then ∫ y in spatialDomain D, f y ∂η.toMeasure
  else ∫ x, field D η l a (t,x) * f x

theorem single_test (l t : ℝ≥0) (ha : 0 ≤ a)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    receipt D η l t a f + a * (∫ p, field D η l a p *
      stableTest D t f (p.1.toNNReal,p.2) ∂Clock.spaceTime t) =
        if l ≤ t then ∫ y, stableTest D t f (l,y) ∂η.toMeasure else 0 := by
  by_cases h : l < t
  · have hh := test_clock D η h.le ha hf hb
    simp only [read,ite_eq_right h.ne] at hh
    rw [ite_eq_left h.le,receipt,ite_eq_right h.ne]
    have eq : (fun x => field D η l a (t,x) * f x) = fun x => damp D η l a t x * f x := by
      funext x
      simp only [field,ite_eq_left (NNReal.coe_lt_coe.mpr h)]
    rw [eq]
    exact hh
  have z : (∫ p, field D η l a p * stableTest D t f (p.1.toNNReal,p.2)
      ∂Clock.spaceTime t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [cutoff_ae t] with p hp
    simp [field,not_lt.mpr (hp.le.trans (NNReal.coe_le_coe.mpr (not_lt.mp h)))]
  rw [z,mul_zero,add_zero]
  rcases (not_lt.mp h).eq_or_lt with rfl|hl
  · simp [receipt,emission]
  · simp [receipt,hl.ne',not_le.mpr hl,field,not_lt.mpr (NNReal.coe_le_coe.mpr hl.le)]

end Unified.Theory11.Damping07
#print axioms Unified.Theory11.Damping07.vector_int
#print axioms Unified.Theory11.Damping07.vector_action
#print axioms Unified.Theory11.Damping07.single_vector
#print axioms Unified.Theory11.Damping07.single_space
#print axioms Unified.Theory11.Damping07.single_test
