/- Pinned from Local16/RootMoment.lean at 7295bccc9.
Only the module paths and namespace change for the isolated group build. -/
import Unified.Local17.Root16Layers
import Unified.ResolvePoissonFinite

/-! L¹ convergence of the original canonical primitives for a signed
stable integrand. Retain only the root moment of the amplitude clock. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.BridgeScale
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Root16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} {g : Ω × Point → ℝ}

def driver (H : Ω → ℝ≥0 → ℝ → ℝ) (z : Ω × Point) :=
  H z.1 z.2.1 z.2.2.1 * max z.2.2.2 0

theorem clock_meas (a : Index) (hh : MarkedPredictable F (driver H)) (T : ℝ≥0) :
    Measurable (amplitudeClock a H 0 T) := by
  have he : amplitudeClock a H 0 T = fun ω => (C a)⁻¹ * spent a (driver H) ω T := by
    funext ω
    unfold driver
    rw [spent_amplitude (H := H) a ω T (hh.measurable.comp measurable_prodMk_left),
      ← mul_assoc,ENNReal.inv_mul_cancel (C_pos a).ne' (C_lt_top a).ne,one_mul]
    rfl
  rw [he]
  exact measurable_const.mul ((spent_adapted hh a T).mono (F.le T) le_rfl)

theorem scaled_driver (a : Index) (hh : MarkedPredictable F (driver H))
    (T : ℝ≥0) (ω : Ω) {l : ℝ} (hl : 0 < l) :
    spent a (fun z => driver H z / l) ω T =
      C a * (amplitudeClock a H 0 T ω / ENNReal.ofReal (l ^ a.val)) := by
  let K := fun w s y => H w s y / l
  have he : (fun z => driver H z / l) = driver K := by
    funext z
    simp only [driver,K,div_mul_eq_mul_div]
  have hm : Measurable (fun p : Point => K ω p.1 p.2.1 * max p.2.2 0) := by
    change Measurable (fun p => driver K (ω,p))
    rw [← he]
    exact (hh.measurable.comp measurable_prodMk_left).div_const _
  rw [he]
  unfold driver
  rw [spent_amplitude (H := K) a ω T hm]
  have ha := (zero_lt_one.trans a.property.1).le
  have hn := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl a.val)).ne'
  congr 1
  rw [amplitudeClock,div_eq_mul_inv,← lintegral_mul_const' _ _ hn]
  apply lintegral_congr
  intro s
  rw [← lintegral_mul_const' _ _ hn]
  apply lintegral_congr
  intro y
  rw [show K ω s y = H ω s y / l from rfl,Real.eNorm_eq_ofReal_abs,abs_div,abs_of_pos hl,
    ENNReal.ofReal_div_of_pos hl,ENNReal.div_rpow_of_nonneg _ _ ha,
    ENNReal.ofReal_rpow_of_nonneg hl.le ha,Real.eNorm_eq_ofReal_abs,div_eq_mul_inv]

theorem uniform_error_tail (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hh : MarkedPredictable F (driver H))
    (hd : ∀ z, |g z| ≤ |driver H z|) (T : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | ∃ t ≤ T, l < |I t ω|} ≤ layerBound a (amplitudeClock a H 0 T) P l := by
  refine (hi.tail hp T hl).trans ?_
  unfold layerBound maximalConstant
  rw [mul_assoc,← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top (C_lt_top a)).ne]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ω
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min ((min_le_left ..).trans (le_max_left ..)) ?_
  refine (min_le_right ..).trans (le_trans ?_ (mul_le_mul_left (le_max_right ..) _))
  rw [← scaled_driver a hh T ω hl]
  apply lintegral_mono
  intro p
  have hv : ‖g (ω,p) / l‖ₑ ≤ ‖driver H (ω,p) / l‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs,abs_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hd _) (abs_nonneg _))
  exact min_le_min (pow_le_pow_left₀ zero_le hv 2) hv

theorem error_tail (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hh : MarkedPredictable F (driver H))
    (hd : ∀ z, |g z| ≤ |driver H z|) (T : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P {ω | l < |I T ω|} ≤ layerBound a (amplitudeClock a H 0 T) P l := by
  refine le_trans ?_ (uniform_error_tail hi hp hh hd T hl)
  exact measure_mono (fun ω h => ⟨T,le_rfl,h⟩)

omit m in
theorem trunc_error (a : Index) (n : ℕ) (g : Ω × Point → ℝ) (z : Ω × Point) :
    |(trunc (exhaustion a) Nat.cast g n - g) z| ≤ |g z| := by
  rw [Pi.sub_apply,trunc]
  by_cases h : z.2 ∈ (exhaustion a n).carrier
  · rw [indicator_of_mem h]
    change |max (-(n:ℝ)) (min (n:ℝ) (g z)) - g z| ≤ |g z|
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    rw [abs_le]
    rcases le_total (g z) (n:ℝ) with h₁|h₁
    · rw [min_eq_right h₁]
      rcases le_total (-(n:ℝ)) (g z) with h₂|h₂
      · rw [max_eq_right h₂,sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
      · rw [max_eq_left h₂,abs_of_nonpos (by linarith : g z ≤ 0)]
        constructor <;> linarith
    · rw [min_eq_left h₁,max_eq_right (by linarith),abs_of_nonneg (hn.trans h₁)]
      constructor <;> linarith
  · rw [indicator_of_notMem h,zero_sub,abs_neg]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem window_compensated (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    Compensated D g (D.value g) := by
  have hv : LocalOne a P g := fun _ => ae_of_all _ fun ω =>
    (Laplace.section_int h ω).integrableOn.hasFiniteIntegral
  exact ((D.canonical_iff g _).mp (D.converges_one h.pred hv)).compensated h.pred hv.localCost

omit [F.IsRightContinuous] in
theorem driver_adapted (hi : Compensated D g I) : Adapted F I := by
  have he := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  intro t S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (D.integral_adapted hi.localCost hi.predictable t hS)
  filter_upwards [he] with ω hw
  simp only [mem_preimage,hw t]

theorem canonical_l1 (hi : Compensated D (driver H) I) (T : ℝ≥0)
    (hc : (∫⁻ ω, amplitudeClock a H 0 T ω ^ (1/a.val) ∂P) < ∞) :
    Tendsto (fun n => ∫⁻ ω, ‖D.value (trunc (exhaustion a) Nat.cast (driver H) n) T ω -
      I T ω‖ₑ ∂P) atTop (𝓝 0) := by
  let u := trunc (exhaustion a) Nat.cast (driver H)
  have hu : Approx a F (driver H) u := canonical hi.predictable a
  refine layer_limit (clock_meas a hi.predictable T) hc
    (Y := fun n ω => D.value (u n) T ω - I T ω) ?_ ?_ ?_
  · intro n
    exact ((D.value_adapted (hu.finite n) T).sub (driver_adapted hi T)).mono (F.le T) le_rfl
  · intro n l hl
    have he := (window_compensated D (hu.finite n)).sub hi
    exact error_tail he.isIntegral he.predictable hi.predictable (trunc_error a n _) T hl
  · intro l hl
    have hv := (D.canonical_iff (driver H) I).mpr hi.isIntegral T l hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => bot_le) (fun _ => measure_mono (fun _ h => ⟨T,le_rfl,h⟩))

end Unified.Local17.Root16

#check Unified.Local17.Root16.driver
#print axioms Unified.Local17.Root16.driver
#check Unified.Local17.Root16.clock_meas
#print axioms Unified.Local17.Root16.clock_meas
#check Unified.Local17.Root16.scaled_driver
#print axioms Unified.Local17.Root16.scaled_driver
#check Unified.Local17.Root16.uniform_error_tail
#print axioms Unified.Local17.Root16.uniform_error_tail
#check Unified.Local17.Root16.error_tail
#print axioms Unified.Local17.Root16.error_tail
#check Unified.Local17.Root16.trunc_error
#print axioms Unified.Local17.Root16.trunc_error
#check Unified.Local17.Root16.window_compensated
#print axioms Unified.Local17.Root16.window_compensated
#check Unified.Local17.Root16.driver_adapted
#print axioms Unified.Local17.Root16.driver_adapted
#check Unified.Local17.Root16.canonical_l1
#print axioms Unified.Local17.Root16.canonical_l1
