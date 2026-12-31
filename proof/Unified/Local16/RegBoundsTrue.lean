import Unified.Local16.RegBoundsBase
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {α : Stable.Index}

variable [F.IsComplete P] [F.IsRightContinuous]

open Unified.Stable
variable {D : MarkedPRM α P F} {I : ℝ≥0 → Ω → ℝ}

omit [F.IsRightContinuous] in
theorem jump_zero {g : Ω × Point → ℝ} (hi : Compensated D g I) :
    I 0 =ᵐ[P] 0 := by
  have h (n : ℕ) : ∀ᵐ ω ∂P, |I 0 ω| ≤ 1/((n:ℝ)+1) := by
    have hx := hi.isIntegral.tail hi.predictable 0 (show 0 < 1/((n:ℝ)+1) by positivity)
    simp only [risk,spent_zero,min_eq_right zero_le_one,lintegral_zero,
      mul_zero,nonpos_iff_eq_zero] at hx
    rw [ae_iff]
    refine measure_mono_null ?_ hx
    exact fun ω hw => ⟨0,rfl,lt_of_not_ge hw⟩
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (Eventually.of_forall hw)) (abs_nonneg _))

theorem jump_true (hp : Paths.PredictableField F.predictable b)
    {B : ℝ} {f : ℝ≥0 × ℝ → ℝ} (hf : ∀ z, ‖f z‖ ≤ B)
    (hm : RootMoment P α.val b) (hi : Compensated D (timeMarkField 1 b f) I) :
    Martingale I F P := by
  apply Local16.root_martingale (H := fun ω s y => Gaussian.integrand 1 b f s ω y) hi
  intro t
  simp_rw [amplitudeClock_eq α (Gaussian.integrand 1 b f)]
  exact scalar_moment hp hf (zero_lt_one.trans α.property.1) (hm t)

omit m in
theorem prim_clip (α : Stable.Index) (N : Measure Point) (τ : Ω → ℝ≥0)
    (b : Paths.Field Ω) (ω : Ω) (f : ℝ≥0 × ℝ → ℝ) (n : ℕ) (t : ℝ≥0) :
    primitive α N (fun q => timeMarkField 1 (clip τ b) f (ω,q)) n t =
      primitive α N (fun q => timeMarkField 1 b f (ω,q)) n (min t (τ ω)) := by
  let S := {q : Point | q.1 ≤ τ ω}
  have hs : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have ei : (fun q => clipMark n (timeMarkField 1 (clip τ b) f (ω,q))) =
      S.indicator (fun q => clipMark n (timeMarkField 1 b f (ω,q))) := by
    funext q
    by_cases ht : q.1 ≤ τ ω
    · rw [indicator_of_mem (show q ∈ S from ht)]
      simp [clip,timeMarkField,ht]
    · rw [indicator_of_notMem (show q ∉ S from ht)]
      simp [clip,timeMarkField,ht,clipMark]
  have es : S ∩ ((exhaustion α n).carrier ∩ {q : Point | q.1 ≤ t}) =
      (exhaustion α n).carrier ∩ {q : Point | q.1 ≤ min t (τ ω)} := by
    ext q
    simp only [mem_inter_iff,mem_ofPred_eq,le_min_iff,S]
    tauto
  unfold primitive
  simp_rw [ei,integral_indicator hs,Measure.restrict_restrict hs,es]

theorem jump_clip (hp : Paths.PredictableField F.predictable b)
    {τ : Ω → ℝ≥0} (st : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (fin : ∀ᵐ ω ∂P, ∀ t, clock α.val (clip τ b) ω t < ∞)
    (hi : Compensated D (timeMarkField 1 b 1) I) :
    Compensated D (timeMarkField 1 (clip τ b) 1)
      (fun s ω => I (min s (τ ω)) ω) := by
  have h := clip_pred st hp
  have hc : LocalCost α P (timeMarkField 1 (clip τ b) 1) :=
    timeMarkField_localCost h zero_le_one (B := 1) (fun _ => by simp)
      (by rw [mul_one]; exact fin)
  refine IsIntegral.compensated ?_ (timeMarkField_predictable h 1 measurable_one) hc
  intro T ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hi.isIntegral T ε he) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t,ht,hε⟩
  exact ⟨min t (τ ω),(min_le_left ..).trans ht,by
    simpa only [prim_clip] using hε⟩

theorem jump_pre (hp : Paths.PredictableField F.predictable b)
    (fin : ∀ᵐ ω ∂P, ∀ t, clock α.val b ω t ≠ ∞)
    (hi : Compensated D (timeMarkField 1 b 1) I)
    (eq : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass : ℝ) + I t ω)
    (T : ℝ≥0) : (∫⁻ ω, (X T ω : Measure ℝ) univ ∂P) ≤ μ.mass := by
  let τ (n : ℕ) := Local16.ClockRoot.hit T α.val b (n+1)
  have ha := zero_lt_one.trans α.property.1
  have st (n) : IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) := Local16.ClockRoot.hit_stop hp
  have hb (n : ℕ) (ω : Ω) (t : ℝ≥0) : clock α.val (clip (τ n) b) ω t ≤ (n:ℝ≥0∞)+1 := by
    rw [clip_clock _ _ ha]
    exact (Local16.ClockRoot.accrued_mono α.val b ω (min_le_right ..)).trans
      (Local16.ClockRoot.cap_B (m:=(n:ℝ≥0∞)+1) (T:=T) (a:=α.val) (v:=b) ω)
  have hc (n) := jump_clip hp (st n) (ae_of_all _ fun ω t => (hb n ω t).trans_lt
    (by simp)) hi
  have hr (n) : RootMoment P α.val (clip (τ n) b) := by
    intro t
    refine (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (hb n ω t)
      (one_div_nonneg.mpr ha.le))).trans_lt ?_
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ha.le) (by simp)
  refine mass_fatou eq T τ (fun n s ω => I (min s (τ n ω)) ω)
    (fun n => jump_true (clip_pred (st n) hp) (B := 1) (fun _ => by simp) (hr n) (hc n))
    (fun n => jump_zero (hc n)) (fun n ω => by rw [min_eq_right
      (show τ n ω ≤ T from Local16.RootAux.first_le)]) ?_
  filter_upwards [fin] with ω hw
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (hw T)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Local16.RootAux.first_top (Local16.ClockRoot.accrued_mono α.val b ω)
    (hk.trans_le ((Nat.cast_le.mpr hn).trans le_self_add))

variable {H : ℝ≥0 → Ω → ℝ → ℝ} {W : WhiteNoise P F}

def localTime (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
  (min (t : WithTop ℝ≥0) (energyStop H n ω)).untopA

omit m in
theorem local_le (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    localTime H n t ω ≤ t := by
  unfold localTime
  cases energyStop H n ω using WithTop.recTopCoe with
  | top => rw [min_eq_left le_top]; exact le_refl t
  | coe r => rw [← WithTop.coe_min]; exact min_le_left t r

omit [IsProbabilityMeasure P] [F.IsComplete P] in
theorem local_end (hp : PredictableField F H) (hl : LocallySquareIntegrable P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, localTime H n t ω = t := by
  filter_upwards [(hl.isLocalizingSequence hp).tendsto_top] with ω hw
  filter_upwards [hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
  exact stoppedProcess_eq_of_le (u:=fun s (_ : Ω) => s) (τ:=energyStop H n) (ω:=ω) hn.le

theorem white_pre (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (eq : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass : ℝ) + Real.sqrt 2 * localIntegral W hp hl t ω)
    (T : ℝ≥0) : (∫⁻ ω, (X T ω : Measure ℝ) univ ∂P) ≤ μ.mass := by
  obtain ⟨_,hz,_,_,hm⟩ := localIntegral_spec W hp hl
  refine mass_fatou (F:=F) (M := fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω)
    eq T (fun n => localTime H n T)
    (fun n => Real.sqrt 2 • stoppedProcess (localIntegral W hp hl) (energyStop H n))
    (fun n => (hm n).smul _) ?_ (fun _ _ => rfl) (local_end hp hl T)
  intro n
  exact ae_of_all _ fun ω => by
    have he : localTime H n 0 ω = 0 := le_bot_iff.mp (local_le H n 0 ω)
    change Real.sqrt 2 * localIntegral W hp hl (localTime H n 0 ω) ω = 0
    simp [he,hz]

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Domination by the maximal process turns every stopped martingale into
a convergent sequence in L¹ at each deterministic time. -/
theorem peak_true {M : ℝ≥0 → Ω → ℝ} (had : Adapted F M)
    (hc : ∀ ω, Continuous (fun s => M s ω))
    (hs : ∀ n, Martingale (stoppedProcess M (energyStop H n)) F P)
    (he : ∀ t, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, localTime H n t ω = t)
    (hf : ∀ t, (∫⁻ ω, Tail.peak (Tail.size M) t ω ∂P) < ∞) : Martingale M F P := by
  let Z (n : ℕ) := stoppedProcess M (energyStop H n)
  have hle (t : ℝ≥0) (ω : Ω) (s : ℝ≥0) (hs : s ≤ t) :
      ‖M s ω‖ₑ ≤ Tail.peak (Tail.size M) t ω := le_iSup₂_of_le s hs le_rfl
  have hint (t) : Integrable (M t) P := by
    refine ⟨(had.measurable (i:=t)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun ω => hle t ω t le_rfl).trans_lt (hf t)
  have hlim (t) : Tendsto (fun n => ∫⁻ ω, ‖Z n t ω - M t ω‖ₑ ∂P) atTop (𝓝 0) := by
    have hpeak := Tail.peak_meas_cadlag had (fun ω => (hc ω).isCadlag) t
    let K := Tail.peak (Tail.size M) t
    rw [← lintegral_zero (μ:=P)]
    refine tendsto_lintegral_of_dominated_convergence (fun ω => K ω + K ω)
      (fun n => ((((hs n).1 t).measurable.mono (F.le t) le_rfl).sub had.measurable).eNorm) ?_ ?_ ?_
    · intro n
      exact ae_of_all _ fun ω => eNorm_sub_le.trans (add_le_add
        (hle t ω _ (local_le H n t ω))
        (hle t ω _ le_rfl))
    · rw [lintegral_add_left hpeak]
      exact ENNReal.add_ne_top.mpr ⟨(hf t).ne,(hf t).ne⟩
    · filter_upwards [he t] with ω hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with n hn
      change (0:ℝ≥0∞) = ‖M (localTime H n t ω) ω - M t ω‖ₑ
      simp [hn]
  have hv (t) (A : Set Ω) : Tendsto (fun n => ∫ ω in A, Z n t ω ∂P) atTop
      (𝓝 (∫ ω in A, M t ω ∂P)) :=
    tendsto_setIntegral_of_L1 _ (hint t).1
      (Eventually.of_forall fun n => (hs n).integrable t) (hlim t) A
  refine ⟨fun t => (had t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro A hA _
  exact tendsto_nhds_unique_of_eventuallyEq (hv s A) (hv t A)
    (Eventually.of_forall fun n => (hs n).setIntegral_eq hst hA)

theorem white_true (W : WhiteNoise P F) (hp : Paths.PredictableField F.predictable b)
    {B : ℝ} {f : ℝ≥0 × ℝ → ℝ} (hf : ∀ z, ‖f z‖ ≤ B) (hm : RootMoment P 2 b)
    (p : PredictableField F (Gaussian.integrand 1 b f))
    (l : LocallySquareIntegrable P (Gaussian.integrand 1 b f)) :
    Martingale (fun t ω => Real.sqrt 2 * localIntegral W p l t ω) F P := by
  let H := Gaussian.integrand 1 b f
  let M := fun t ω => Real.sqrt 2 * localIntegral W p l t ω
  obtain ⟨hi,hz,had,_,hs⟩ := localIntegral_spec W p l
  have ad : Adapted F M := by
    intro t
    let : MeasurableSpace Ω := F t
    exact measurable_const.mul (had t).measurable
  have hc (ω) : Continuous (fun t => M t ω) := continuous_const.mul (hi.1 ω)
  have h0 : M 0 = 0 := by funext ω; simp [M,hz]
  have sqb : Tail.SquareBound P F M (pathEnergy H) := by
    intro U V hu hv huv t ht
    simpa only [M,← ofReal_norm,← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs,
      sq_abs] using Gaussian.stopped_energy_le W p l hu hv huv t ht
  refine peak_true ad hc (fun n => (hs n).smul (Real.sqrt 2)) (local_end p l) ?_
  intro t
  have hmax := Tail.gaussian_max sqb hc h0
    (by intro r; let : MeasurableSpace Ω := F r; exact (ad r).eNorm)
    p.measurable_pathEnergy (pathEnergy_mono H)
    (Tail.clock_cap_of_integral (spatialEnergy H)) t le_rfl
  simp only [ENNReal.rpow_one] at hmax
  refine hmax.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have ht := scalar_moment hp hf (by norm_num : (0:ℝ)<2) (hm t)
  simpa only [← Tail.scalar_energy,Tail.energy,Tail.clock,ENNReal.rpow_two,H,
    NNReal.coe_zero] using ht

open Unified.Mild Unified.Gaussian Unified.HeatStart
variable {s : ℝ≥0}

theorem onTime_cut (hst : s ≤ T) (φ : Family) (r : ℝ≥0) (x : ℝ) :
    onTime s φ (r,x) = if r ≤ s then onTime T φ (r,x) else 0 := by
  by_cases hr : r ≤ s
  · simp [onTime,Set.indicator,hr,hr.trans hst]
  · simp [onTime,hr]

open SHEClosed.Actual (white_local)
theorem white_read (W : WhiteNoise P F) {φ : Family} (hst : s ≤ T)
    (p : PredictableField F (integrand 1 b (onTime T φ)))
    (l : LocallySquareIntegrable P (integrand 1 b (onTime T φ)))
    (q : PredictableField F (integrand 1 b (onTime s φ)))
    (k : LocallySquareIntegrable P (integrand 1 b (onTime s φ))) :
    ∀ᵐ ω ∂P, Real.sqrt 2 * localIntegral W q k T ω =
      Real.sqrt 2 * localIntegral W p l s ω := by
  let K := integrand 1 b (onTime s φ)
  have he := white_local W q p k l (isStoppingTime_const F s)
    (fun r ω x _ hr => by
      simp only [integrand,onTime_cut hst φ r x,ite_eq_left (WithTop.coe_le_coe.mp hr)]) s
  have h0 : ∀ᵐ ω ∂P, pathEnergy K T ω - pathEnergy K s ω = 0 := by
    filter_upwards [k s] with ω hw
    rw [← Gaussian.TailWalsh.energy_diff K hst hw]
    refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : ¬r.toNNReal ≤ s := fun hr' => hr.1.not_ge (Real.toNNReal_le_iff_le_coe.mp hr')
    simp [spatialEnergy,K,integrand,onTime_cut hst φ r.toNNReal,hr']
  have hstop := Gaussian.stopped_energy_le W q k (isStoppingTime_const F s)
    (isStoppingTime_const F T) (fun _ => hst) T (fun _ => le_rfl)
  rw [lintegral_congr_ae (show (fun ω => pathEnergy K T ω - pathEnergy K s ω) =ᵐ[P]
    fun _ => 0 from h0),lintegral_zero,mul_zero,nonpos_iff_eq_zero] at hstop
  have hm (r) : Measurable (localIntegral W q k r) :=
    ((localIntegral_spec W q k).2.2.1 r).measurable.mono (F.le r) le_rfl
  have hz := (lintegral_eq_zero_iff (((measurable_const.mul (hm T)).sub
    (measurable_const.mul (hm s))).pow_const (2 : ℕ)).ennreal_ofReal).mp hstop
  filter_upwards [he,hz] with ω hw hh
  rw [← hw le_rfl]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (ENNReal.ofReal_eq_zero.mp hh) (sq_nonneg _)))

omit [F.IsRightContinuous] in
theorem jump_read {φ : Family} {I K : ℝ≥0 → Ω → ℝ} (hst : s ≤ T)
    (hi : Stable.Compensated D (Stable.timeMarkField 1 b (onTime T φ)) I)
    (hk : Stable.Compensated D (Stable.timeMarkField 1 b (onTime s φ)) K) :
    K T =ᵐ[P] I s := by
  have he : Stable.timeMarkField 1 b (onTime s φ) =
      Stable.timeMarkField 1 (clip (fun _ => s) b) (onTime T φ) := by
    funext z
    by_cases hz : z.2.1 ≤ s <;> simp [Stable.timeMarkField,onTime_cut hst,clip,hz]
  rw [he] at hk
  have hh : Stable.IsIntegral D
      (fun ω q => Stable.timeMarkField 1 (clip (fun _ => s) b) (onTime T φ) (ω,q))
      (fun t ω => I (min t s) ω) := by
    intro t ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hi.isIntegral t ε hε) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    rintro ω ⟨v,hv,h⟩
    exact ⟨min v s,(min_le_left ..).trans hv,by simpa only [prim_clip] using h⟩
  filter_upwards [hk.isIntegral.unique hh] with ω hw
  simpa only [min_eq_right hst] using hw T

def TrueOperator (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) :=
  ∀ T : ℝ≥0, ∃ J, Operator P X T J ∧ ∀ φ : Family, Good (onTime T φ) →
    ∃ I, Martingale I F P ∧ ∀ s ≤ T, Good (onTime s φ) → J (onTime s φ) =ᵐ[P] I s

theorem white_operator (h : Gaussian.RootInput W 1 μ X b) (hm : RootMoment P 2 b) :
    TrueOperator P F X := by
  intro T
  obtain ⟨J,op,hJ⟩ := h.operator T
  refine ⟨J,op,?_⟩
  intro φ hf
  obtain ⟨p,l,_⟩ := hJ _ hf
  obtain ⟨B,hB⟩ := hf.2
  refine ⟨_,white_true W h.predictable hB hm p l,?_⟩
  intro s hst hg
  obtain ⟨q,k,he⟩ := hJ _ hg
  exact he.trans (white_read W hst p l q k)

theorem jump_operator (h : Stable.RootInput D 1 μ X b) (hm : RootMoment P α.val b) :
    TrueOperator P F X := by
  intro T
  obtain ⟨J,op,hJ⟩ := h.operator T
  refine ⟨J,op,?_⟩
  intro φ hf
  obtain ⟨I,hi,_⟩ := hJ _ hf
  obtain ⟨B,hB⟩ := hf.2
  refine ⟨I,jump_true h.predictable hB hm hi,?_⟩
  intro s hst hg
  obtain ⟨K,hk,he⟩ := hJ _ hg
  exact he.trans (jump_read hst hi hk)

end RegularizedBounds
