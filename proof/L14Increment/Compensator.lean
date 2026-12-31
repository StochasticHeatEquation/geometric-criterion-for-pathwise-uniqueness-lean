import L14Increment.Coupled
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

namespace Band
variable (J : Band a k α) {A B : ℝ}

def measure := (marks a).restrict J.layer.S

instance : IsFiniteMeasure J.measure :=
  ⟨by rw [measure,Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr J.layer.finite⟩

def shift (A B : ℝ) := relabel a J.lo J.hi (share α A B)

theorem preserve_shift (A B : ℝ) : MeasurePreserving (J.shift A B) J.measure J.measure := by
  rw [measure,J.support]
  exact relabel_on _ J.pos J.ord _

def inc (A B z : ℝ) := A * J.layer.tag (J.shift A B z) - B * J.layer.tag z

def exponent (A : ℝ) := ∫ z, psi (A * J.layer.tag z) ∂J.measure
def gapExponent (A B : ℝ) := ∫ z, psi (J.inc A B z) ∂J.measure

theorem inc_nonneg (ha : 0 < α) (hb : 0 ≤ B) (l : B ≤ A)
    {z : ℝ} (hz : z ∈ J.layer.S) : 0 ≤ J.inc A B z := by
  have h := J.jump ha (J.support ▸ hz) hb l
  rw [max_eq_left (J.layer.limits z hz).1,
    max_eq_left (J.layer.limits _ ((J.stays z _).mpr hz)).1] at h
  exact sub_nonneg.mpr h

theorem psi_pos (t : ℝ) : 0 ≤ psi t := by
  unfold psi
  linarith [Real.add_one_le_exp (-t)]

theorem psi_le {t : ℝ} (h : 0 ≤ t) : psi t ≤ t := by
  unfold psi
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]

theorem psi_int (ha : 0 ≤ A) : Integrable (fun z => psi (A * J.layer.tag z)) J.measure := by
  have m : Measurable (fun z => psi (A * J.layer.tag z)) := by
    have := J.layer.borel
    unfold psi
    fun_prop
  refine (integrable_const (μ:=J.measure) (A*k)).mono_nonneg m.aestronglyMeasurable
    (Eventually.of_forall fun _ => psi_pos _) ?_
  filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
  have p := J.layer.limits z hz
  exact (psi_le (mul_nonneg ha p.1)).trans (mul_le_mul_of_nonneg_left p.2 ha)

theorem gap_int (ha : 0 < α) (hb : 0 ≤ B) (l : B ≤ A) :
    Integrable (fun z => psi (J.inc A B z)) J.measure := by
  have m : Measurable (fun z => psi (J.inc A B z)) := by
    have := J.layer.borel
    have := (J.preserve_shift A B).measurable
    unfold psi inc
    fun_prop
  refine (integrable_const (μ:=J.measure) (A*k)).mono_nonneg m.aestronglyMeasurable
    (Eventually.of_forall fun _ => psi_pos _) ?_
  filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
  have ht := J.layer.limits (J.shift A B z) ((J.stays z _).mpr hz)
  exact (psi_le (J.inc_nonneg ha hb l hz)).trans
    ((sub_le_self _ (mul_nonneg hb (J.layer.limits z hz).1)).trans
      (mul_le_mul_of_nonneg_left ht.2 (hb.trans l)))

theorem gap_compensator (ha : 1 < α) (hb : 0 ≤ B) (l : B ≤ A) :
    J.exponent A - J.exponent B - J.gapExponent A B ∈
      Icc 0 (rate a J.lo * J.scale^2 * A^2 * factor α) := by
  have p := J.preserve_shift A B
  have m : Measurable (fun z => psi (A * J.layer.tag z)) := by
    have := J.layer.borel
    unfold psi
    fun_prop
  have h := J.psi_int (hb.trans l)
  have e : J.exponent A = ∫ z, psi (A * J.layer.tag (J.shift A B z)) ∂J.measure := by
    rw [← integral_map p.measurable.aemeasurable m.aestronglyMeasurable,p.map_eq]
    rfl
  have hw : Integrable (fun z => psi (A * J.layer.tag (J.shift A B z))) J.measure :=
    p.integrable_comp_of_integrable h
  rw [e,exponent,gapExponent,← integral_sub hw (J.psi_int hb),
    ← integral_sub (hw.sub' (J.psi_int hb))
      (J.gap_int (zero_lt_one.trans ha) hb l)]
  have hf : Measurable (defect α J.cut J.scale A B) := by
    have m : Measurable (upper α J.cut A B) :=
      upper_meas measurable_const measurable_const measurable_id _ _
    unfold defect psi lower tail
    fun_prop
  have eq : J.measure.map (fraction a.val J.lo) =
      ENNReal.ofReal (rate a J.lo) • quantiles J.cut := by
    rw [measure,J.support]
    exact marks_quantiles _ J.pos J.ord
  have t := mixed_bound ha J.cut_pos J.cut_le J.nonneg hb l (rate_pos a J.pos).le
  rw [← eq,integral_map (meas_fraction ..).aemeasurable hf.aestronglyMeasurable] at t
  refine Eq.mpr (congrArg (fun x => x ∈ Icc 0 (rate a J.lo * J.scale^2 * A^2 * factor α))
    (integral_congr_ae ?_)) t
  filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
  have hz' : z ∈ Icc J.lo J.hi := J.support ▸ hz
  dsimp only [inc,shift,defect]
  rw [J.tag_move _ hz',J.tag _ hz']
  unfold lower upper
  ring

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.inc_nonneg
#print axioms SHEUnified.L14Increment.Band.psi_int
#print axioms SHEUnified.L14Increment.Band.gap_int
#print axioms SHEUnified.L14Increment.Band.gap_compensator
