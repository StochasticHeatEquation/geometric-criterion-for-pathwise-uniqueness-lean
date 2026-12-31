import Unified.TailWindow
import Unified.TailMax

/-! Gaussian window moments and a truncated-energy probability estimate,
uniform in the number of coordinates. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]
    [F.IsRightContinuous]

theorem small_probability {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ≥0∞}
    (hs : SquareBound P F M A)
    (hc : ∀ ω, Continuous (fun s => M s ω)) (hz : M 0 = 0)
    (hx : Adapted F (size M)) (ha : Adapted F A)
    (hm : ∀ ω, Monotone (fun s => A s ω)) (hcap : ClockCap A)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s ≤ t, ε < ‖M s ω‖} ≤
      3 * ∫⁻ ω, min 1 (A t ω / ENNReal.ofReal (ε^2)) ∂P := by
  let l := ENNReal.ofReal ε
  let d := ENNReal.ofReal (ε^2)
  have hd : 0 < d := ENNReal.ofReal_pos.mpr (pow_pos hε 2)
  have hd' : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hdet : Detect (size M) := detect_cont fun ω => (hc ω).eNorm
  let U := hit (size M) t l
  let C := hit A t d
  let V := fun ω => min (U ω) (C ω)
  have hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)) := by
    simp only [V,WithTop.coe_min]
    exact (hit_stop hx hdet t l).min (hit_stop ha (detect_mono hm) t d)
  have hvt (ω) : V ω ≤ t := (min_le_left ..).trans (hit_le ..)
  have he := hs (U := fun _ => 0) (V := V) (isStoppingTime_const F 0) hv
    (fun _ => bot_le) t hvt
  simp only [hz,Pi.zero_apply,sub_zero] at he
  let S := {ω | l < peak (size M) t ω}
  let risk := fun ω => min 1 (A t ω / d)
  have hr : Measurable risk :=
    measurable_const.min (((ha t).mono (F.le t) le_rfl).div_const d)
  have hS : MeasurableSet S := measurableSet_lt measurable_const (peak_meas hx hdet t)
  have hstep (ω) : S.indicator (fun _ => (1:ℝ≥0∞)) ω ≤
      risk ω + ‖M (V ω) ω‖ₑ ^ 2 / d := by
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      by_cases h : A t ω ≤ d
      · have hct : C ω = t := le_antisymm (hit_le ..) (le_of_not_gt fun hh => by
          obtain ⟨s,hs',hl⟩ := (hit_lt (X:=A) (ω:=ω) (b:=d) le_rfl).mp hh
          exact hl.not_ge ((hm ω hs'.le).trans h))
        have hV : V ω = U ω := by simp only [V,hct,min_eq_left (show U ω ≤ t from hit_le ..)]
        refine le_trans ?_ le_add_self
        rw [hV, ENNReal.le_div_iff_mul_le (.inl hd.ne') (.inl hd'), one_mul]
        rw [show d = l^2 from ENNReal.ofReal_pow hε.le 2]
        exact pow_le_pow_left₀ bot_le (le_hit_val (X:=size M) (hc ω).eNorm hw) 2
      refine le_trans (b:=risk ω) ?_ le_self_add
      exact le_min le_rfl ((ENNReal.le_div_iff_mul_le (.inl hd.ne') (.inl hd')).mpr
        (by rw [one_mul]; exact le_of_not_ge h))
    rw [indicator_of_notMem hw]
    exact zero_le
  have hbound : (∫⁻ ω, ‖M (V ω) ω‖ₑ ^ 2 / d ∂P) ≤ 2 * ∫⁻ ω, risk ω ∂P := by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hd.ne')]
    refine (mul_le_mul_of_nonneg_right he zero_le).trans ?_
    rw [mul_assoc,← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hd.ne')]
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← div_eq_mul_inv]
    refine le_min ?_ (ENNReal.div_le_div_right (tsub_le_self.trans (hm ω (hvt ω))) _)
    rw [ENNReal.div_le_iff hd.ne' hd', one_mul]
    exact tsub_le_self.trans ((hm ω (show V ω ≤ C ω from min_le_right ..)).trans (hcap _ _ _))
  refine (measure_mono (t := S) ?_).trans ?_
  · rintro ω ⟨s,hs',he'⟩
    exact lt_of_lt_of_le (show l < size M s ω from by
      rw [size,← ofReal_norm]; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le |>.mpr he')
      (le_iSup₂_of_le s hs' le_rfl)
  · have hh := lintegral_mono (μ:=P) hstep
    rw [lintegral_indicator hS,setLIntegral_const,one_mul,lintegral_add_left hr] at hh
    refine hh.trans ((add_le_add le_rfl hbound).trans_eq ?_)
    change (∫⁻ ω, risk ω ∂P) + 2 * (∫⁻ ω, risk ω ∂P) = 3 * (∫⁻ ω, risk ω ∂P)
    ring

variable [F.IsComplete P] [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {H : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ ι}
    (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    {r T : ℝ≥0} (hfin : ∀ᵐ ω ∂P, windowEnergy r T H ω ≠ ∞)
    {G : Set Ω} {q : ℝ}

omit m in
theorem energy_cap (H : ℝ≥0 → Ω → ℝ → E) : ClockCap (energy H) :=
  clock_cap_of_integral (fun ω s => ∫⁻ y : ℝ, ‖H s.toNNReal ω y‖ₑ ^ 2)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem size_adapted {M : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hM : Adapted F M) :
    Adapted F (size M) := by
  intro s
  let : MeasurableSpace Ω := F s
  exact (hM s).eNorm

theorem finite_max (hl : ∀ i, LocallySquareIntegrable P (coord H i))
    (t : ℝ≥0) (hq : 1 ≤ q) :
    (∫⁻ ω, peak (size (Z W h hl)) t ω ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω, energy H t ω ^ (q/2) ∂P :=
  gaussian_max (fun hu hv huv t ht => stopped_energy_le W h hl hu hv huv t ht)
    (Z_continuous W h hl) (Z_zero W h hl) (size_adapted (Z_adapted W h hl))
    (energy_adapted h) (energy_mono H) (energy_cap H) t hq

theorem finite_moment (hG : MeasurableSet[F r] G) (hq : 1 ≤ q) :
    (∫⁻ ω in G, peak (size (Z W (window_pred h r T) (window_local h hfin))) T ω ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω in G, windowEnergy r T H ω ^ (q/2) ∂P := by
  have hh := finite_max W (mask_window_pred h hG T) (mask_window_local h hfin hG) T hq
  have hm := F.le r _ hG
  rw [← lintegral_indicator hm, ← lintegral_indicator hm]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hh.trans (le_of_eq ?_))
  · filter_upwards [Z_mask_window W h hfin hG] with ω hw
    by_cases hg : ω ∈ G
    · simp only [indicator_of_mem hg,peak,size,hw]
    simp [indicator_of_notMem hg,peak,size,hw,ENNReal.zero_rpow_of_pos
      (zero_lt_one.trans_le hq)]
  · congr 1
    apply lintegral_congr
    intro ω
    by_cases hg : ω ∈ G
    · simp only [energy_mask,indicator_of_mem hg,energy_window]
    simp only [energy_mask,indicator_of_notMem hg,ENNReal.zero_rpow_of_pos
      (half_pos (zero_lt_one.trans_le hq))]

theorem finite_probability (T' : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T', ε < ‖Z W (window_pred h r T) (window_local h hfin) t ω‖} ≤
      3 * ∫⁻ ω, min 1 (windowEnergy r T H ω / ENNReal.ofReal (ε^2)) ∂P := by
  let hp := window_pred h r T
  let hl := window_local h hfin
  have hh := small_probability (P:=P) (F:=F) (M:=Z W hp hl) (A:=energy (window r T H))
    (fun hu hv huv t ht => stopped_energy_le W hp hl hu hv huv t ht)
    (Z_continuous W hp hl) (Z_zero W hp hl) (size_adapted (Z_adapted W hp hl))
    (energy_adapted hp) (energy_mono _) (energy_cap _) T' hε
  exact hh.trans (mul_le_mul_of_nonneg_left (lintegral_mono fun ω =>
    min_le_min le_rfl (ENNReal.div_le_div_right (energy_window_le r T H T' ω) _)) zero_le)

end Unified.Tail
#print axioms Unified.Tail.small_probability
#print axioms Unified.Tail.finite_max
#print axioms Unified.Tail.finite_moment
#print axioms Unified.Tail.finite_probability
