/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Strips.lean. -/
import Unified.Local17.PinActualAgreement
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Conditional G17Closed.Weighted
open scoped ENNReal NNReal Topology Unified.Conv
noncomputable section
namespace G17Closed.Actual

variable {Ω : Type*} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ r k x : ℝ} {n : ℕ} {q : ℚ}
    {L : Conv.Space →L[ℝ] Output} {B : Output →L[ℝ] Output}
    {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → Output}

theorem evolve_scale (μ : FiniteMeasure ℝ) (hr : 0 < r) (k : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HeatStart.evolve (Weighted.start μ r k) p.1 p.2 =
      HeatStart.evolve μ (r*p.1) (Real.sqrt r*p.2) / r^k := by
  have hs := Real.sqrt_pos.mpr hr
  unfold HeatStart.evolve Weighted.start
  rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,integral_smul_nnreal_measure,
    NNReal.smul_def,Real.coe_toNNReal _ (by positivity),smul_eq_mul,
    integral_map_of_stronglyMeasurable (f:=fun y => heatKernel p.1 (p.2-y))
      (φ:=fun z => z/Real.sqrt r) (by fun_prop)
      (((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).stronglyMeasurable)]
  have h (z : ℝ) : heatKernel p.1 (p.2-z/Real.sqrt r) =
      Real.sqrt r * heatKernel (r*p.1) (Real.sqrt r*p.2-z) := by
    have h' := scale_heat hr hp (p.2-z/Real.sqrt r)
    rw [mul_sub,mul_div_cancel₀ _ hs.ne',eq_div_iff hs.ne'] at h'
    rw [mul_comm,← h']
  simp_rw [h]
  rw [integral_const_mul]
  field_simp

def remainder (M : ℝ≥0 → Ω → Conv.Space) (r k : ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  M r.toNNReal ω (dilate r p) / r^k

theorem rescaled (hr : 0 < r) (k : ℝ) {ω : Ω} (h : Conv.Represents r.toNNReal μ u M ω) :
    ∀ᵐ p ∂unitBox, (row u r k ω p : ℝ) =
      HeatStart.evolve (Weighted.start μ r k) p.1 p.2 + remainder M r k ω p := by
  have he := h.2.2
  unfold Clock.spaceTime at he
  rw [Real.coe_toNNReal _ hr.le] at he
  have hp : ∀ᵐ p ∂unitBox, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [pull_ae hr he,hp] with p h' hpos
  change (u (dilate r p).1.toNNReal ω (dilate r p).2 : ℝ) =
    HeatStart.evolve μ (dilate r p).1 (dilate r p).2 + _ at h'
  rw [evolve_scale μ hr k p hpos.1]
  simp only [row,scaled,field,NNReal.coe_div,Real.coe_toNNReal _ (Real.rpow_pos_of_pos hr k).le,
    h',add_div,remainder]
  rfl

theorem read_before (hr : 0 < r) (hL : Reads r k x (endCut n) L)
    (hB : Cut q B) {ω : Ω}
    (he : eligible a (a*γ) x (row u r k ω) n q)
    (hm : ((r*q).toNNReal : WithTop ℝ≥0) ≤ gate a (a*γ) x r k u n ω →
      B (L (M r.toNNReal ω)) = B (N r.toNNReal ω)) :
    ∀ᵐ p ∂unitBox.restrict (before q), N r.toNNReal ω p = w x p * remainder M r k ω p := by
  have h := hB (L (M r.toNNReal ω))
  rw [hm (gate_ge hr he)] at h
  apply (ae_restrict_iff' (show MeasurableSet (before q) from
    measurableSet_lt measurable_fst measurable_const)).mpr
  filter_upwards [h,hB (N r.toNNReal ω),hL (M r.toNNReal ω)] with p h₁ h₂ h₃ hp
  have hc : p ∈ before (endCut n) := lt_of_lt_of_le (show p.1 < q from hp) he.1
  rw [indicator_of_mem hp] at h₁ h₂
  rw [indicator_of_mem hc] at h₃
  exact (h₂.symm.trans h₁).trans h₃

theorem dominates {T : ℝ≥0} {ω : Ω} (hz : N 0 ω = 0) :
    l2 (fun p => ‖N T ω p‖ₑ) ≤ Tail.maximum 0 T N ω := by
  rw [← output_norm]
  exact le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from ⟨T.coe_nonneg,le_rfl⟩)
    (by rw [Real.toNNReal_coe,hz,sub_zero])

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {X : Paths.Process Ω} {p : ℝ}

theorem gaussian_strips (h : Gaussian.Solution W γ μ X u) (hp : 1 ≤ p) :
    Strips P u μ 2 γ p (whiteC (2*γ*p)) := by
  intro r hr x
  have hg : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hj : 1 ≤ 2*γ := by linarith [h.admissible.1]
  obtain ⟨M,j,hm⟩ := Conv.gaussian_mild h r.toNNReal
  refine ⟨remainder M r (scaling 2 γ),hm.mono fun _ hw => rescaled hr _ hw,?_⟩
  intro n
  obtain ⟨L,hL⟩ := reader hr (endCut_lt n) (scaling 2 γ) x
  have ha := arrival_pred h.paths.predictable hr 2 γ x n L
  have hf := ae_of_all P (arrival_finite h.paths.predictable (by norm_num) hg h.admissible.2 hr hL)
  obtain ⟨ι,hι,⟨e⟩⟩ := Tail.basis_exists Output
  let := hι.to_subtype
  obtain ⟨N,l⟩ := Tail.walsh_exists e W ha hf
  refine ⟨fun ω => ⇑(N r.toNNReal ω),Tail.maximum 0 r.toNNReal N,
    ae_of_all _ fun ω => (Lp.stronglyMeasurable _).measurable,
    Tail.maximum_meas l.1 (fun ω => (l.2.1 ω).isCadlag) _ _,
    l.zero.mono (fun _ hz => dominates (hz 0 le_rfl)),?_,
    white_emission l (one_le_mul_of_one_le_of_one_le hj hp)
      (arrival_energy h.paths.predictable (by norm_num) hg h.admissible.2 hr hL)⟩
  intro q _ _
  obtain ⟨B,hB⟩ := output_cut q
  have hs := gate_stop (a:=2) (j:=2*γ) (k:=scaling 2 γ) (x:=x) (n:=n) h.paths.predictable hr
  have hpa : past (r*(q:ℝ)).toNNReal L B (Conv.integrand r.toNNReal γ u) :=
    no_future hr hL hB γ u
  filter_upwards [white_agreement hs hpa j l] with ω hw he
  exact read_before hr hL hB he hw

theorem stable_strips (h : Stable.LocalSolution D γ μ X u) :
    Strips P u μ α.val γ 1 (jumpC α (α.val*γ*1)) := by
  intro r hr x
  have ha0 := zero_lt_one.trans α.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) h.admissible.1
  have hj : 1 ≤ α.val*γ*1 := by rw [mul_one]; exact (div_le_iff₀' ha0).mp h.admissible.1
  have hj' : α.val*γ*1 < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha0
  obtain ⟨M,j,hm⟩ := Conv.stable_mild h r.toNNReal
  refine ⟨remainder M r (scaling α.val γ),hm.mono fun _ hw => rescaled hr _ hw,?_⟩
  intro n
  obtain ⟨L,hL⟩ := reader hr (endCut_lt n) (scaling α.val γ) x
  have ha := arrival_pred h.paths.predictable hr α.val γ x n L
  have hf := ae_of_all P (arrival_finite h.paths.predictable α.property.1 hg h.admissible.2 hr hL)
  obtain ⟨ι,hι,⟨e⟩⟩ := Tail.basis_exists Output
  let := hι.to_subtype
  obtain ⟨N,l⟩ := Tail.jump_exists e D ha MeasurableSet.univ hf
  refine ⟨fun ω => ⇑(N r.toNNReal ω),Tail.maximum 0 r.toNNReal N,
    ae_of_all _ fun ω => (Lp.stronglyMeasurable _).measurable,
    Tail.maximum_meas l.1 l.2.1 _ _,
    l.zero.mono (fun _ hz => dominates (hz 0 le_rfl)),?_,
    jump_emission l ha hj hj' (arrival_energy h.paths.predictable α.property.1 hg h.admissible.2 hr hL)⟩
  intro q _ _
  obtain ⟨B,hB⟩ := output_cut q
  have hpa : past (r*(q:ℝ)).toNNReal L B (Conv.integrand r.toNNReal γ u) :=
    no_future hr hL hB γ u
  filter_upwards [jump_agreement hpa (Conv.integrand_pred h.paths.predictable _ _)
    (Conv.stable_clock h _) ha hf j l] with ω hw he
  exact read_before hr hL hB he hw

end G17Closed.Actual
