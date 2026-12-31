import K3EventStable
import K3Strip
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Theory05.Walsh
abbrev XT := ℝ≥0 × ℝ

def cost (f : AbsorptionSign.Test) (d T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (w : Ω) (p : XT) :=
  (f p.2 / (d:ℝ)) • Tail.window 0 T H p.1 w p.2

def src (f : AbsorptionSign.Test) (d T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (w : Ω) :=
  Theory05.Walsh.Shift.Vector.product (Tail.window 0 T H) (White.control f d) w

theorem to_real (T : ℝ≥0) :
    MeasurePreserving (Prod.map NNReal.toReal (id : ℝ → ℝ)) (base 0 T) (Theory05.Walsh.slab T) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : MeasurePreserving NNReal.toReal (time.restrict (Ioc 0 T))
      (volume.restrict (Ioc (0:ℝ) T)) := by
    refine ⟨he.measurable,?_⟩
    have e : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by ext s; simp
    rw [← e, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      time, he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  simpa only [base,zero_add,Theory05.Walsh.slab] using ht.prod (MeasurePreserving.id (volume : Measure ℝ))

theorem src_int (ph : Tail.Pred F H) (sf : HasCompactSupport (⇑f)) (d : ℝ≥0)
    {w : Ω} (hc : Tail.clock a.val 0 T H w ≠ ∞) :
    Integrable (src f d T H w) (Theory05.Walsh.slab T) := by
  let V := fun p : ℝ × ℝ => H p.1.toNNReal w p.2
  have mv : Measurable V := ph.meas.comp (measurable_const.prodMk measurable_id)
  have ha := zero_lt_one.trans a.property.1
  have hv : MemLp V (ENNReal.ofReal a.val) (Theory05.Walsh.slab T) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top mv.aestronglyMeasurable, ENNReal.toReal_ofReal ha.le,
      Theory05.Walsh.slab,lintegral_prod _ (mv.eNorm.pow_const a.val).aemeasurable]
    exact lt_top_iff_ne_top.mpr hc
  let J : Set (ℝ × ℝ) := Prod.snd ⁻¹' tsupport (⇑f)
  have mj : MeasurableSet J := (isClosed_tsupport _).measurableSet.preimage measurable_snd
  have fj : Theory05.Walsh.slab T J < ∞ := by
    have ej : J = univ ×ˢ tsupport (⇑f) := by ext; simp [J]
    rw [ej, Theory05.Walsh.slab,Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) sf.measure_lt_top
  haveI : IsFiniteMeasure ((Theory05.Walsh.slab T).restrict J) := isFiniteMeasure_restrict.mpr fj.ne
  have iv : Integrable (J.indicator V) (Theory05.Walsh.slab T) :=
    (integrable_indicator_iff mj).mpr ((hv.restrict J).integrable (ENNReal.one_le_ofReal.mpr a.property.1.le))
  have ms : MeasurableSet {p : ℝ × ℝ | p.1.toNNReal ∈ Ioc 0 d} :=
    (measurable_real_toNNReal.comp measurable_fst) measurableSet_Ioc
  let A := {p : ℝ × ℝ | p.1.toNNReal ∈ Ioc 0 d}
  have ii : Integrable (fun p => (-(f p.2 / (d:ℝ)) / Real.sqrt 2) • J.indicator V p)
      (Theory05.Walsh.slab T) := by
    apply iv.bdd_smul (by fun_prop) (C:=‖f‖ / (d:ℝ) / Real.sqrt 2)
    filter_upwards with p
    rw [norm_div,norm_neg,norm_div,Real.norm_of_nonneg d.coe_nonneg,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (f.norm_coe_le_norm _) d.coe_nonneg)
      (Real.sqrt_nonneg _)
  apply (ii.indicator ms).congr
  have ae : ∀ᵐ p ∂Theory05.Walsh.slab T, p.1 ∈ Ioc (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae] with p hp
  have ht : p.1.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  simp only [src,Theory05.Walsh.Shift.Vector.product,readAt,Tail.window,ht,ite_true]
  by_cases h : p.1.toNNReal ∈ Ioc 0 d
  · have e : -(f p.2 / (d:ℝ)) / Real.sqrt 2 = White.control f d p.1.toNNReal w p.2 := by
      rw [div_eq_iff (by positivity),mul_comm,White.sign f h]
    rw [indicator_of_mem (show p ∈ A from h)]
    by_cases j : p ∈ J
    · rw [indicator_of_mem j,e]
    have z : f p.2 = 0 := by_contra fun hn => j (subset_tsupport _ hn)
    simp [← e,z]
  rw [indicator_of_notMem (show p ∉ A from h)]
  simp [h,White.control,Theory05.Walsh.kernel,timeWindow]
#print axioms src_int
end SHEUnified.K3.Cut