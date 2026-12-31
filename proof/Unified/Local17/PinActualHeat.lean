/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Heat.lean. -/
import Unified.Local17.PinActualNoise
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild G17Closed.Joint G17Closed.Conditional G17Closed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {γ q a r : ℝ}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F} {T : ℝ≥0}

def probe (u : Paths.Field Ω) (γ r x : ℝ) (T : ℝ≥0) :=
  Gaussian.integrand γ u (onTime T (MildKernel.φ r x))

omit m in
theorem probe_energy (x : ℝ) :
    Tail.clock a 0 T (probe u γ r x T) = energy a 0 T (heatInput (field u) γ r x) := by
  funext ω
  unfold Tail.clock energy
  rw [NNReal.coe_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hm : s.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  apply lintegral_congr
  intro y
  simp only [probe,Gaussian.integrand,onTime,indicator_of_mem hm,MildKernel.φ,heatInput,field,
    Real.coe_toNNReal _ hs.1.le]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem test_finite (hu : Paths.PredictableField F.predictable u)
    (hi : LMass P (field u) (a*γ)) (ha : 0 < a) (hg : 0 < γ)
    {f : Test} (hf : Good f) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a 0 T (Gaussian.integrand γ u f) ω ≠ ∞ := by
  by_cases hT : 0 < T
  · obtain ⟨C,hc⟩ := hf.2
    filter_upwards [hi T hT] with ω hω
    have hh : Measurable (field u ω) := (field_measurable F hu).comp
      ((measurable_const (a:=ω)).prodMk measurable_id)
    have hC := ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.ofReal_ne_top (r:=C))
    have hm := ENNReal.mul_ne_top hC hω
    unfold boxMeasure at hm
    rw [lintegral_prod _ (hh.coe_nnreal_ennreal.pow_const _).aemeasurable,← lintegral_const_mul' _ _ hC] at hm
    unfold Tail.clock
    rw [NNReal.coe_zero]
    refine ne_top_of_le_ne_top hm (lintegral_mono fun s => ?_)
    dsimp only
    rw [← lintegral_const_mul' _ _ hC]
    apply lintegral_mono
    intro y
    dsimp only [Gaussian.integrand,field]
    rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le,
      Real.eNorm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) γ),← ENNReal.ofReal_rpow_of_nonneg
        (NNReal.coe_nonneg _) hg.le,ENNReal.ofReal_coe_nnreal,← ENNReal.rpow_mul,mul_comm γ,← ofReal_norm]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hc _)) ha.le) _
  · have h : T = 0 := le_antisymm (le_of_not_gt hT) bot_le
    simp [Tail.clock,h]

omit m in
theorem probe_window (u : Paths.Field Ω) (γ r x : ℝ) (T : ℝ≥0) :
    (fun s ω y => inner ℝ (1:ℝ) (Tail.window 0 T (probe u γ r x T) s ω y)) =
      probe u γ r x T := by
  funext s ω y
  by_cases h : s ∈ Ioc 0 T <;> simp [Tail.window,probe,Gaussian.integrand,onTime,h]

omit m in
theorem probe_mark (u : Paths.Field Ω) (γ r x : ℝ) (T : ℝ≥0) :
    Stable.markedSlice (fun ω s y => inner ℝ (1:ℝ) (probe u γ r x T s ω y)) 0 T univ =
      Stable.timeMarkField γ u (onTime T (MildKernel.φ r x)) := by
  funext z
  by_cases h : z.2.1 ∈ Ioc 0 T <;>
    simp [Stable.markedSlice,Stable.timeMarkField,probe,Gaussian.integrand,onTime,h]

theorem gaussian_heat (h : Gaussian.Solution W γ μ X u) (hq : 1 ≤ q) (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ HeatWindows P F (field u) J 2 γ q T (whiteC q) := by
  obtain ⟨J,op,ho⟩ := h.operator T
  refine ⟨J,op,?_⟩
  intro r hr x
  have hg : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hc := MildKernel.good_onTime hr x
  obtain ⟨hp,hL,he⟩ := ho _ hc
  have hf := test_finite h.paths.predictable (gaussian_mass h) (by norm_num) hg hc T
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  have hh : Tail.Pred F (probe u γ r x T) := hp
  obtain ⟨M,j⟩ := Tail.walsh_exists b W hh hf
  refine ⟨fun s => M s.toNNReal,?_,?_,?_⟩
  · rw [maximum_eq]
    exact Tail.maximum_meas j.1 (fun ω => (j.2.1 ω).isCadlag) _ _
  · have hs := j.scalarize 1
    rw [probe_window] at hs
    obtain ⟨_,_,hs⟩ := hs
    filter_upwards [he,hs,j.zero] with ω e h' z
    rw [Real.toNNReal_coe,Real.toNNReal_zero,z 0 le_rfl,sub_zero,e]
    simpa only [Real.inner_apply,mul_one,one_mul] using! (h' T).symm
  · rw [maximum_eq,← probe_energy]
    exact white_windows j hq

theorem stable_heat (h : Stable.LocalSolution D γ μ X u) (hq : 1 ≤ q) (hlt : q < α.val)
    (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ HeatWindows P F (field u) J α.val γ q T (jumpC α q) := by
  obtain ⟨J,op,ho⟩ := h.operator T
  refine ⟨J,op,?_⟩
  intro r hr x
  have ha := zero_lt_one.trans α.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) h.admissible.1
  have hc := MildKernel.good_onTime hr x
  obtain ⟨I,hi,he⟩ := ho _ hc
  have hf := test_finite h.paths.predictable (stable_mass h) ha hg hc T
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  have hh : Tail.Pred F (probe u γ r x T) := Gaussian.predictable_integrand h.paths.predictable γ hc.1
  obtain ⟨M,j⟩ := Tail.jump_exists b D hh MeasurableSet.univ hf
  refine ⟨fun s => M s.toNNReal,?_,?_,?_⟩
  · rw [maximum_eq]
    exact Tail.maximum_meas j.1 j.2.1 _ _
  · have hs := j.scalarize hh MeasurableSet.univ hf 1
    rw [probe_mark] at hs
    filter_upwards [he,hi.unique hs,j.zero] with ω e h' z
    rw [Real.toNNReal_coe,Real.toNNReal_zero,z 0 le_rfl,sub_zero,e,h' T]
    simp
  · rw [maximum_eq,← probe_energy]
    exact jump_windows j hh MeasurableSet.univ hq hlt
end G17Closed.Actual
