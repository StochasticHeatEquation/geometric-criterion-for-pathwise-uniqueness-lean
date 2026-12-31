import Unified.Laplace30.OrderCharge

/-! Compensation is applied to the actual accepted atoms with the
pre-jump value. The intensity is never bounded artificially. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14 Unified.Theory14.Dual SHEUnified.R3
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
set_option maxHeartbeats 420000
variable {D : Finset ℤ} {Ω : Type} {L : Model D} {x : Profile} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {V W : Start D → ChainField Ω}

def paid (L : Model D) (N : ℤ → Ω → Measure Raw) (W : ChainField Ω)
    (T : ℝ≥0) (x : Profile) (i : ↥D) (ω : Ω) :=
  ∑ p ∈ (actualList L N W i T ω).toFinset, decrease L x (W (p.1,ω)) i p.2.1

def due (L : Model D) (W : ChainField Ω) (T : ℝ≥0) (x : Profile) (i : ↥D) (ω : Ω) :=
  ∫ s, charge L x i (W (s,ω)) ∂dt T

theorem pre_post {f : Profile} {X U : ChainField Ω} {ω : Ω}
    (h : GlobalDynamics L N f X U ω) (T : ℝ≥0) :
    ∀ᵐ r ∂Theory13.slab 0 (T:ℝ), X (r.toNNReal,ω) = U (r.toNNReal,ω) := by
  let A := {p ∈ acceptedMarks L N U ω | p.2.1 ≤ T}
  have hz : volume ((fun p : ℤ × Raw => (p.2.1:ℝ)) '' A) = 0 :=
    ((h.finite T).image _).countable.measure_zero _
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (ae_iff.mpr (by simp only [not_not]; exact hz) : ∀ᵐ r : ℝ ∂volume,
      r ∉ (fun p : ℤ × Raw => (p.2.1:ℝ)) '' A)] with r hr hn
  by_contra ne
  obtain ⟨p,hp,he⟩ := (h.changes _ (Real.toNNReal_pos.mpr hr.1)).mp ne
  have ht : (p.2.1:ℝ) = r := by rw [he,Real.coe_toNNReal _ hr.1.le]
  exact hn ⟨p,⟨hp,NNReal.coe_le_coe.mp (ht.trans_le hr.2)⟩,ht⟩

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
theorem due_post (h : StrongFamily L P F N V W) (f : Start D)
    (x : Profile) (T : ℝ≥0) (i : ↥D) :
    due L (W f) T x i =ᵐ[P] fun ω =>
      ∫ r in Ioc (0:ℝ) (T:ℝ), charge L x i (V f (r.toNNReal,ω)) := by
  filter_upwards [h.paths] with ω hw
  rw [due,Killed.clock_integral,intervalIntegral.integral_of_le T.coe_nonneg]
  exact integral_congr_ae ((pre_post (hw.1 f) T).mono fun _ he =>
    congrArg (charge L x i) he.symm)

theorem jump_compensation (c : CommonDriver L P F N) (h : StrongFamily L P F N V W)
    (f : Start D) (T : ℝ≥0) (hx : x ∈ cone D) (i : ↥D) :
    Integrable (paid L N (W f) T x i) P ∧ Integrable (due L (W f) T x i) P ∧
    (∫ ω, paid L N (W f) T x i ω ∂P) = ∫ ω, due L (W f) T x i ω ∂P := by
  let v : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (decrease L x (W f z.1) i z.2)
  let J := fun ω => ((actualList L N (W f) i T ω).map
    (fun p => v ((p.1,ω),p.2.1))).sum
  have mv : Measurable[F.predictable.prod inferInstance] v := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hw : Measurable (W f) := h.predictable f
    have ma : Measurable (fun z : Profile × ℝ => decrease L x z.1 i z.2) := by
      unfold decrease Theory13.laplace
      fun_prop
    exact (ma.comp ((hw.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have mw : Measurable (W f) :=
    (h.predictable f).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have pos (p) : W f p ∈ cone D := fun i _ => (h.nonnegative f p i).2
  obtain ⟨b,hb⟩ := charge_bound L hx i
  have int (ω) : Integrable (fun s => charge L x i (W f (s,ω))) (dt T) :=
    Integrable.of_bound ((charge_meas L x i).comp
      (mw.comp measurable_prodMk_right)).aestronglyMeasurable b
      (ae_of_all _ fun _ => hb _ (pos _))
  have nd (ω) : 0 ≤ due L (W f) T x i ω :=
    integral_nonneg fun _ => charge_nn L hx (pos _) i
  have idue : Integrable (due L (W f) T x i) P := by
    refine (integrable_const (μ:=P) (∫ _s, b ∂dt T)).mono'
      (((charge_meas L x i).comp mw).stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (nd ω)]
    exact integral_mono (int ω) (integrable_const _) fun s =>
      (le_abs_self _).trans (hb _ (pos _))
  obtain ⟨mj,eq⟩ := actual_jump_intensity c h f i T mv
  have hj : (∫⁻ ω, J ω ∂P) = ENNReal.ofReal (∫ ω, due L (W f) T x i ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal idue (ae_of_all _ nd)]
    refine eq.trans (lintegral_congr fun ω => ?_)
    rw [due,ofReal_integral_eq_lintegral_ofReal (int ω)
      (ae_of_all _ fun s => charge_nn L hx (pos (s,ω)) i)]
    exact lintegral_congr fun s => charge_integral L hx (pos (s,ω)) i
  have jf := hj.trans_ne ENNReal.ofReal_ne_top
  have jp : (fun ω => (J ω).toReal) =ᵐ[P] paid L N (W f) T x i := by
    filter_upwards [actual_records c h] with ω hw
    unfold J paid
    rw [← List.sum_toFinset _ (hw f i T).1.ordered.nodup,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun p hp => ENNReal.toReal_ofReal ?_
    have haz := (((hw f i T).2 p).mp (List.mem_toFinset.mp hp)).1.2.2.2.1
    exact mul_nonneg (exp_pos _).le (mark_nn hx (L.hε.le.trans haz) i)
  refine ⟨(integrable_toReal_of_lintegral_ne_top mj jf).congr jp,idue,?_⟩
  rw [← integral_congr_ae jp,integral_toReal mj (ae_lt_top' mj jf),hj,
    ENNReal.toReal_ofReal (integral_nonneg nd)]

end Unified.Laplace30.DualOrder.Lattice
