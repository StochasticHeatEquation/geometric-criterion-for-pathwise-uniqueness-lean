import Unified.LinearInputs16.MarkEntry
import L43.Closure

/-! Subtract the large-mark compensator before using the B115
finite-variance estimates. The corrected map has a second moment
bound, linearity, adapted projections and the stopping identity.
No martingale assertion is made for the corrected map. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ≥0 → Ω → ℝ → E}

omit m [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem power_ambient (T : ℝ≥0) (U : Set ℝ) (f : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    power T U f ω ≤ power T univ f ω :=
  lintegral_mono' (Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (subset_univ U))) le_rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
theorem power_slice (hp : Pred F f) (T : ℝ≥0) (ω : Ω) :
    power T univ f ω = ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  have hx : Measurable (vecTest f ω) := (vec_meas hp).comp measurable_prodMk_left
  rw [power,box,timeSpace,← Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ (hx.eNorm.pow_const (2 : ℕ)).aemeasurable,
    Clock.spaceTime,lintegral_prod _ ((slice_meas hp ω).eNorm.pow_const (2 : ℕ)).aemeasurable,
    Unified.Clock.time_comap]
  simp only [slice,Real.toNNReal_coe,vecTest]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem box_of_slice (hp : Pred F f) {ω : Ω}
    (hw : MemLp (slice f ω) 2 (Clock.spaceTime T)) :
    MemLp (vecTest f ω) 2 (box T U) := by
  have hx : Measurable (vecTest f ω) := (vec_meas hp).comp measurable_prodMk_left
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hx.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  refine (power_ambient T U f ω).trans_lt ?_
  rw [power_slice hp,← lp_sq hw.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hw.eLpNorm_lt_top

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem to_square (hp : Pred F f)
    (hf : ∀ᵐ ω ∂P, MemLp (slice f ω) 2 (Clock.spaceTime T)) :
    Square P T U f := hf.mono fun _ hw => box_of_slice hp hw

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem of_square (hp : Pred F f) (hf : Square P T univ f) :
    ∀ᵐ ω ∂P, MemLp (slice f ω) 2 (Clock.spaceTime T) := by
  filter_upwards [hf] with ω hw
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (slice_meas hp ω).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  rw [← power_slice hp,power,← lp_sq hw.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hw.eLpNorm_lt_top

include hb in
omit [IsProbabilityMeasure P] [CompleteSpace E] in
theorem corrected_square (a : Index) (M : ℝ) {X : Ω → E} {C : ℝ≥0}
    (hp : Pred F f) (hf : ∀ᵐ ω ∂P, MemLp (slice f ω) 2 (Clock.spaceTime T))
    (h : (∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P) ≤
      (C : ℝ≥0∞) * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) :
    (∫⁻ ω, ‖X ω - vectorDrift a T U M f ω‖ₑ ^ 2 ∂P) ≤
      (2 * (C : ℝ≥0∞) + 2 * driftFactor a M T U) *
        ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  have hle : ∀ᵐ ω ∂P, ‖X ω - vectorDrift a T U M f ω‖ₑ ^ 2 ≤
      2 * ‖X ω‖ₑ ^ 2 + 2 * (driftFactor a M T U * power T univ f ω) := by
    filter_upwards [to_square (U := U) hp hf] with ω hw
    exact (Theory10.sub_sq _ _).trans (add_le_add le_rfl (mul_le_mul_right
      ((Theory10.drift_bound a M le_rfl hw).trans
        (mul_le_mul_right (power_ambient T U f ω) _)) _))
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_right _ (show Measurable (fun ω => 2 * (driftFactor a M T U * power T univ f ω)) from
    measurable_const.mul (measurable_const.mul (power_meas hp T univ))),lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (drift_fin hb a M T),
    add_mul,mul_assoc,mul_assoc]
  simp_rw [power_slice hp]
  exact add_le_add (mul_le_mul_right h _) le_rfl
end

include hu in
omit m in
theorem drift_stop (a : Index) (M : ℝ)
    (ρ : Ω → ℝ≥0) (hρ : ∀ ω, ρ ω ≤ T) (ω : Ω) :
    vectorDrift a T U M (stopField (liftTime ρ) u) ω =
    vectorDrift a (ρ ω) U M u ω := by
  have hs : Ioc 0 (ρ ω) ×ˢ U ⊆ Ioc 0 T ×ˢ U :=
    fun _ h => ⟨⟨h.1.1,h.1.2.trans (hρ ω)⟩,h.2⟩
  unfold vectorDrift
  rw [← Measure.restrict_restrict_of_subset hs]
  apply congrArg (_ • ·)
  rw [← integral_indicator (s := Ioc 0 (ρ ω) ×ˢ U) (measurableSet_Ioc.prod hu)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hu)] with q hq
  by_cases hq' : q.1 ≤ ρ ω
  · rw [indicator_of_mem (show q ∈ Ioc 0 (ρ ω) ×ˢ U from ⟨⟨hq.1.1,hq'⟩,hq.2⟩),
      vecTest,stopField]
    exact ite_eq_left (And.intro hq.1.1 (WithTop.coe_le_coe.mpr hq'))
  · rw [indicator_of_notMem (show q ∉ Ioc 0 (ρ ω) ×ˢ U from fun h => hq' h.1.2),
      vecTest,stopField,ite_eq_right (fun h => hq' (WithTop.coe_le_coe.mp h.2))]

include hb in
omit [IsProbabilityMeasure P] in
theorem drift_sub (a : Index) (M : ℝ) {f g : Input Ω}
    (hf : InputL2 P F T f) (hg : InputL2 P F T g) :
    ∀ᵐ ω ∂P, vectorDrift a T U M (f-g) ω =
      vectorDrift a T U M f ω - vectorDrift a T U M g ω := by
  let := finite_box hb T
  filter_upwards [to_square (U := U) hf.pred hf.mem,to_square (U := U) hg.pred hg.mem]
    with ω h1 h2
  unfold box at h1 h2
  rw [vectorDrift,vectorDrift,vectorDrift,← smul_sub,
    ← integral_sub (h1.integrable one_le_two) (h2.integrable one_le_two)]
  rfl

include hb in
omit [IsProbabilityMeasure P] in
theorem drift_test (a : Index) (M : ℝ) {f : Input Ω}
    (hf : InputL2 P F T f) (x : Space) :
    ∀ᵐ ω ∂P, ⟪x,vectorDrift a T U M f ω⟫ =
      vectorDrift a T U M (Group16Stop.coord x f) ω := by
  let := finite_box hb T
  filter_upwards [to_square (U := U) hf.pred hf.mem] with ω hw
  unfold box at hw
  rw [vectorDrift,real_inner_smul_right,← integral_inner (hw.integrable one_le_two)]
  rfl

def corrected (a : Index) (M : ℝ) (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (B : Integral P F T) : Integral P F T where
  vector G t ω := B.vector G t ω - vectorDrift a t U M G ω
  scalar g t ω := B.scalar g t ω - vectorDrift a t U M g ω
  a := (2 * (B.a : ℝ≥0∞) + 2 * driftFactor a M T U).toNNReal
  variance G h hf := by
    rw [ENNReal.coe_toNNReal (by
      have := drift_fin hb a M T
      finiteness)]
    exact corrected_square hb a M h.pred h.mem (B.variance G h hf)
  scalar_variance g h hf := by
    rw [ENNReal.coe_toNNReal (by
      have := drift_fin hb a M T
      finiteness)]
    exact corrected_square hb a M (show Pred F g from h.pred) h.mem (B.scalar_variance g h hf)
  sub G H h k := by
    filter_upwards [B.sub G H h k,drift_sub hb a M h k] with ω he hd
    rw [he,hd]
    abel
  test G h x := by
    filter_upwards [B.test G h x,drift_test hb a M h x] with ω he hd
    rw [inner_sub_right,he,hd]
  stop g h ρ hs hρ := by
    filter_upwards [B.stop g h ρ hs hρ] with ω hw
    rw [hw,drift_stop hu a M ρ hρ]

omit [IsProbabilityMeasure P] in
theorem adapted (a : Index) (M : ℝ) (B : Integral P F T) (h : ScalarAdapted B) :
    ScalarAdapted (corrected a M hu hb B) := fun g hg t ht =>
  (h g hg t ht).sub (drift_read_meas (show Pred F g from hg.pred) a t M hu)
end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.corrected
#print axioms Unified.Theory11.BandClosure.adapted
