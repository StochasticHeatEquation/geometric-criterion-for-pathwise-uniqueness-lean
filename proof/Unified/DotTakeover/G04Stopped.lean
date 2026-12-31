import Unified.DotTakeover.G04Law
import Unified.HeatStart
import Unified.Local16.UniformClockRootPlateau
import Unified.Local16.RegBoundsEnergy

/-! Estimates, tested mild balance, and the identification with the
actual ClockRoot hitting time. -/

open MeasureTheory Set Real Unified
open scoped NNReal ENNReal
noncomputable section
namespace G04.Dual.Stopped

section Estimates
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
   {F : Filtration ℝ≥0 mΩ} {V : Paths.Process Ω} {μ : FiniteMeasure ℝ}
   {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {J : Ω → List Hit}
   {b : Branch} {α γ ε B L : ℝ}
   (q : Stopped P F μ V v σ J α γ b ε L B T)
include q

/-- The tested mild balance at the random endpoint, before compensation. -/
theorem mean_balance {h : Test} (hg : Good h) {U : Ω → ℝ} {d : ℝ}
    (he : ∀ᵐ ω ∂P, U ω = d - b.drift ε * useClock (occ α v σ T ω) (eval h V ω) +
      pay (eval h V ω) id (J ω)) :
    Integrable U P ∧ (∫ ω, U ω ∂P) ≤ d := by
  have hh := b.first q.eps.1
  obtain ⟨_,hi,eq⟩ := q.rate h hg id measurable_id hh.1
  have hW := q.use_int hg
  have hd := hW.const_mul (b.drift ε)
  have h0 : 0 ≤ ∫ ω, useClock (occ α v σ T ω) (eval h V ω) ∂P :=
    integral_nonneg_of_ae ((q.occ_bounds hg).mono fun _ hw => hw.1)
  have hi' := (integrable_const (μ:=P) d).sub' hd
  refine ⟨(hi'.add hi).congr (he.mono fun _ e => e.symm),?_⟩
  rw [integral_congr_ae he, integral_add hi' hi, integral_sub (integrable_const d) hd,
    integral_const_mul,eq,integral_const,probReal_univ,one_smul]
  change d - b.drift ε * _ + (∫ z, z ∂b.rate ε) * _ ≤ d
  linarith only [mul_le_mul_of_nonneg_right hh.2 h0]

theorem mass_mean : Integrable (fun ω => mass (V (endTime T σ ω) ω)) P ∧
    (∫ ω, mass (V (endTime T σ ω) ω) ∂P) ≤ mass μ := by
  refine q.mean_balance flat_good ?_
  filter_upwards [q.path_balance] with ω he
  rw [clock_val]
  exact he

theorem exponential_mean :
    (∫ ω, exp (-mass (V (endTime T σ ω) ω)) ∂P) = exp (-mass μ) + b.symbol ε 1 *
      (∫ ω, useClock (occ α v σ T ω) (eval damping V ω) ∂P) := by
  have hh := b.loss_identity q.eps.1
  obtain ⟨_,hi,eq⟩ := q.rate damping damping_good loss (by unfold loss; fun_prop) hh.1
  have hd := (q.use_int damping_good).const_mul (b.drift ε)
  have hi' : Integrable (fun ω => exp (-mass μ) +
      b.drift ε * useClock (occ α v σ T ω) (eval damping V ω)) P :=
    (integrable_const (μ:=P) (exp (-mass μ))).add hd
  rw [integral_congr_ae q.path_exponential, integral_sub hi' hi, integral_add (integrable_const _) hd,
    integral_const_mul,eq, integral_const,probReal_univ,one_smul, ← hh.2]
  ring

theorem clock_mean :
    (∫ ω, (occ α v σ T ω).real univ ∂P) ≤ (b.symbol 1 1)⁻¹ * exp L := by
  let W ω := useClock (occ α v σ T ω) (eval damping V ω)
  have hw : 0 ≤ ∫ ω, W ω ∂P :=
    integral_nonneg_of_ae ((q.occ_bounds damping_good).mono fun _ h => h.1)
  have hm := q.mass_mean.1
  have he : (∫ ω, exp (-mass (V (endTime T σ ω) ω)) ∂P) ≤ 1 := by
    have h1 : ∀ᵐ ω ∂P, exp (-mass (V (endTime T σ ω) ω)) ≤ 1 :=
      ae_of_all _ fun _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
    have hi : Integrable (fun ω => exp (-mass (V (endTime T σ ω) ω))) P :=
      (integrable_const (μ:=P) (1:ℝ)).mono' hm.aemeasurable.neg.exp.aestronglyMeasurable
      (h1.mono fun ω hx => (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans hx)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const 1) h1
  rw [q.exponential_mean] at he
  have h2 : b.symbol 1 1 * (∫ ω, W ω ∂P) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (b.floor_le q.eps.2) hw).trans
      ((le_add_of_nonneg_left (Real.exp_pos (-mass μ)).le).trans he)
  have h3 : exp (-L) * (∫ ω, (occ α v σ T ω).real univ ∂P) ≤ ∫ ω, W ω ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae (q.clock_int.const_mul _) (q.use_int damping_good) ?_
    filter_upwards [q.below,q.mass_meas,q.occ_fin] with ω hω hp hf
    let : IsFiniteMeasure (occ α v σ T ω) := hf
    have hi : Integrable (fun x : ℝ × ℝ => exp (-pre V ω x.1)) (occ α v σ T ω) := by
      apply (integrable_const (1:ℝ)).mono' (hp.comp measurable_fst).neg.exp.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)
    rw [mul_comm (exp (-L)), ← smul_eq_mul, ← integral_const]
    exact integral_mono_ae (integrable_const _) hi ((occ_ae ω).mono fun x hx =>
      Real.exp_le_exp.mpr (neg_le_neg (hω x.1 hx)))
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h3
  rw [mul_comm]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← one_div,le_div_iff₀ b.floor_pos,mul_comm]
  exact h2

theorem probability :
    P.real {ω | σ ω ≤ T} ≤ mass μ / L + (b.symbol 1 1)⁻¹ * exp L / B := by
  have hL : 0 < L := lt_trans (add_pos_of_pos_of_nonneg zero_lt_one
    (show 0 ≤ mass μ from measureReal_nonneg)) q.level
  have hf := F.le T _ (q.stopping T)
  have hm := q.mass_mean
  have hc := q.clock_int
  have hi : Integrable (fun ω => mass (V (endTime T σ ω) ω) / L +
      (occ α v σ T ω).real univ / B) P := (hm.1.div_const L).add (hc.div_const B)
  rw [← integral_indicator_one hf]
  refine (integral_mono_ae ((integrable_const (μ:=P) (1:ℝ)).indicator hf) hi ?_).trans ?_
  · filter_upwards [q.hit] with ω hh
    have h1 : 0 ≤ mass (V (endTime T σ ω) ω) / L :=
      div_nonneg measureReal_nonneg hL.le
    have h2 : 0 ≤ (occ α v σ T ω).real univ / B :=
      div_nonneg measureReal_nonneg q.budget.le
    by_cases hw : σ ω ≤ T
    · rw [indicator_of_mem (show ω ∈ {ω | σ ω ≤ T} from hw)]
      rcases hh hw with h|h
      · exact le_add_of_le_of_nonneg ((one_le_div hL).mpr h) h2
      · exact le_add_of_nonneg_of_le h1 ((one_le_div q.budget).mpr h)
    · rw [indicator_of_notMem (show ω ∉ {ω | σ ω ≤ T} from hw)]
      exact add_nonneg h1 h2
  · rw [integral_add (hm.1.div_const L) (hc.div_const B), integral_div, integral_div]
    exact add_le_add (div_le_div_of_nonneg_right hm.2 hL.le)
      (div_le_div_of_nonneg_right q.clock_mean q.budget.le)

/-- Mark count estimate from the same compensator, uniform in every
auxiliary jump-count localization. -/
theorem count_mean :
    Integrable (fun ω => ((J ω).length : ℝ)) P ∧
    (∫ ω, ((J ω).length : ℝ) ∂P) ≤ (b.rate ε).real univ * B := by
  let : IsFiniteMeasure (b.rate ε) := b.rate_finite q.eps.1
  have h (ω : Ω) : pay (eval flat V ω) (fun _ => 1) (J ω) = ((J ω).length : ℝ) := by
    induction J ω with
    | nil => simp [pay]
    | cons i l ih =>
      simp only [pay,eval,flat,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
        Nat.cast_one] at ih ⊢
      linarith only [ih]
  obtain ⟨_,hi,eq⟩ := q.rate flat flat_good (fun _ => 1) measurable_const (integrable_const _)
  simp only [h, integral_const,smul_eq_mul,mul_one] at hi eq
  refine ⟨hi,?_⟩
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have H := integral_mono_ae (q.use_int flat_good) (integrable_const B)
    ((q.occ_bounds flat_good).mono fun _ hω => hω.2)
  simpa only [integral_const,probReal_univ,one_smul] using H

end Estimates
end G04.Dual.Stopped
#print axioms G04.Dual.Stopped.mass_mean
#print axioms G04.Dual.Stopped.exponential_mean
#print axioms G04.Dual.Stopped.clock_mean
#print axioms G04.Dual.Stopped.probability
#print axioms G04.Dual.Stopped.count_mean

end

open MeasureTheory Set Real Unified SheTheorem
open scoped ENNReal NNReal
noncomputable section
namespace G04.Dual

/-- Positive heat lag and zero lag must be treated differently, in
particular for the crossing atom at the terminal time. -/
def heat (μ : FiniteMeasure ℝ) (t : ℝ≥0) : Measure ℝ :=
  if t = 0 then μ.toMeasure else volume.withDensity
    (fun x => ENNReal.ofReal (HeatStart.evolve μ t x))

def probe (T : ℝ≥0) (A : Set ℝ) : Test :=
  fun _ s y => if s < T then ∫ x in A, heatKernel (T - s) (y - x)
    else A.indicator (fun _ => (1:ℝ)) y

theorem probe_good (T : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    Good (probe T A) := by
  constructor
  · have h : Measurable (fun z : (ℝ × ℝ × ℝ) × ℝ =>
        heatKernel (T - z.1.2.1) (z.1.2.2 - z.2)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
      fun_prop
    unfold probe
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict A)).measurable
      ((measurable_const.indicator hA).comp (measurable_snd.comp measurable_snd))
  intro m _ s y
  by_cases hs : s < T
  · rw [probe, ite_eq_left hs]
    have ht := sub_pos.mpr hs
    refine ⟨integral_nonneg fun _ => heatKernel_nonneg _ _, ?_⟩
    exact (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ => heatKernel_nonneg _ _) (integrable_heatKernel_sub ht y)).trans_eq
        (integral_heatKernel_sub ht y)
  rw [probe, ite_eq_right hs]
  by_cases hy : y ∈ A <;> simp [hy]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
   {F : Filtration ℝ≥0 mΩ} {V : Paths.Process Ω} {μ : FiniteMeasure ℝ}
   {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {J : Ω → List Hit}
   {b : Branch} {α γ ε B L : ℝ}

/-- Tested mild equation of the absorbing arcs with all atoms added,
evaluated at endTime and transported to T. No expectation occurs here. -/
def MildAt (P : Measure Ω) (μ : FiniteMeasure ℝ) (V : Paths.Process Ω)
    (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) (J : Ω → List Hit)
    (α : ℝ) (b : Branch) (ε : ℝ) (T : ℝ≥0) : Prop :=
  ∀ A, MeasurableSet A → ∀ᵐ ω ∂P,
    (heat (V (endTime T σ ω) ω) (T - endTime T σ ω)).real A =
      (heat μ T).real A - b.drift ε * useClock (occ α v σ T ω) (eval (probe T A) V ω) +
      pay (eval (probe T A) V ω) id (J ω)

omit mΩ in
theorem endTime_of_survive {ω : Ω} (hw : (T : WithTop ℝ≥0) < σ ω) :
    endTime T σ ω = T := by
  unfold endTime
  cases h : σ ω with
  | top => simp
  | coe t =>
    rw [h] at hw
    exact min_eq_left (WithTop.coe_lt_coe.mp hw).le

def survive (V : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (A : Set ℝ) (ω : Ω) :=
  {ω | (T : WithTop ℝ≥0) < σ ω}.indicator (fun ω => (V T ω).toMeasure.real A) ω

theorem Stopped.survival (q : Stopped P F μ V v σ J α γ b ε L B T)
    (hm : MildAt P μ V v σ J α b ε T) {A : Set ℝ} (hA : MeasurableSet A) :
    Integrable (survive V σ T A) P ∧
    (∫ ω, survive V σ T A ω ∂P) ≤ (heat μ T).real A := by
  have hb := q.mean_balance (probe_good T hA) (hm A hA)
  have hs : MeasurableSet {ω | (T : WithTop ℝ≥0) < σ ω} := by
    simpa only [Set.compl_ofPred, not_le] using (F.le T _ (q.stopping T)).compl
  have eq : survive V σ T A = {ω | (T : WithTop ℝ≥0) < σ ω}.indicator
      (fun ω => (heat (V (endTime T σ ω) ω) (T - endTime T σ ω)).real A) := by
    funext ω
    by_cases hw : (T : WithTop ℝ≥0) < σ ω
    · have hw' : ω ∈ {ω | (T : WithTop ℝ≥0) < σ ω} := hw
      rw [survive, indicator_of_mem hw',indicator_of_mem hw',endTime_of_survive hw,
        tsub_self,heat,ite_eq_left rfl]
    · have hw' : ω ∉ {ω | (T : WithTop ℝ≥0) < σ ω} := hw
      rw [survive,indicator_of_notMem hw',indicator_of_notMem hw']
  rw [eq]
  refine ⟨hb.1.indicator hs, (integral_mono (hb.1.indicator hs) hb.1 ?_).trans hb.2⟩
  intro ω
  by_cases hw : (T : WithTop ℝ≥0) < σ ω
  · exact (indicator_of_mem (show ω ∈ {ω | (T : WithTop ℝ≥0) < σ ω} from hw) _).le
  · rw [indicator_of_notMem (show ω ∉ {ω | (T : WithTop ℝ≥0) < σ ω} from hw)]
    exact measureReal_nonneg

theorem Stopped.estimates (run : Stopped P F μ V v σ J α γ b ε L B T)
    (hm : MildAt P μ V v σ J α b ε T) :
    P.real {ω | σ ω ≤ T} ≤ mass μ / L + (b.symbol 1 1)⁻¹ * exp L / B ∧
    (∀ A, MeasurableSet A → Integrable (survive V σ T A) P ∧
      (∫ ω, survive V σ T A ω ∂P) ≤ (heat μ T).real A) ∧
    (∀ q x : ℝ, b.index < q → q < α → 0 ≤ x →
      0 ≤ x ^ b.index - b.symbol ε x ∧
      x ^ b.index - b.symbol ε x ≤ b.gapConst q * ε ^ (q - b.index) * x ^ q) :=
  ⟨run.probability, fun _ h => run.survival hm h,fun _ _ hq hq' hx =>
    b.gap run.eps.1 hq (hq'.le.trans run.alpha.2) hx⟩

end G04.Dual
#print axioms G04.Dual.Stopped.survival
#print axioms G04.Dual.Stopped.estimates

end

open MeasureTheory Set Filter Real Unified Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual
variable {Ω : Type*} {α B L : ℝ} {v : Paths.Field Ω} {T : ℝ≥0}
    {η σ : Ω → WithTop ℝ≥0} {V : Paths.Process Ω}

theorem occ_eq (ha : 0 ≤ α) (ω : Ω) :
    occ α v σ T ω univ = ClockRoot.accrued α v ω (endTime T σ ω) := by
  rw [occ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← Measure.prod_restrict,Measure.restrict_univ,ClockRoot.accrued,Clock.spaceTime]
  apply lintegral_congr
  intro p
  rw [Clock.power,← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) ha,
    ENNReal.ofReal_coe_nnreal]

theorem physical (ha : 0 ≤ α) (ω : Ω) :
    RegularizedBounds.physicalRoot α v (endTime T σ ω) ω =
      (occ α v σ T ω univ) ^ (1/α:ℝ) := by
  rw [RegularizedBounds.physical_root_eq,occ_eq ha]
  rfl

/-- The upstream hit is capped at T. The extra test makes no-hit a genuine
infinity and keeps a first hit exactly at T. -/
def clockTime (T : ℝ≥0) (α : ℝ) (v : Paths.Field Ω) (B : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  if ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T
    then ↑(ClockRoot.hit T α v (ENNReal.ofReal B) ω) else ⊤

def first (η : Ω → WithTop ℝ≥0) (T : ℝ≥0) (α : ℝ) (v : Paths.Field Ω)
    (B : ℝ) (ω : Ω) := min (η ω) (clockTime T α v B ω)

theorem clockTime_stop [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hv : Paths.PredictableField F.predictable v) :
    IsStoppingTime F (clockTime T α v B) := by
  intro t
  have hh : IsStoppingTime F (fun ω => (ClockRoot.hit T α v (ENNReal.ofReal B) ω :
      WithTop ℝ≥0)) := ClockRoot.hit_stop hv
  rcases lt_or_ge t T with h|h
  · have he : {ω | clockTime T α v B ω ≤ t} =
        {ω | (ClockRoot.hit T α v (ENNReal.ofReal B) ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      by_cases ha : ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T
      · simp [clockTime,ha]
      have ht : ClockRoot.hit T α v (ENNReal.ofReal B) ω = T :=
        RootAux.first_top (ClockRoot.accrued_mono α v ω) (lt_of_not_ge ha)
      change clockTime T α v B ω ≤ (t : WithTop ℝ≥0) ↔
        (ClockRoot.hit T α v (ENNReal.ofReal B) ω : WithTop ℝ≥0) ≤ ↑t
      rw [clockTime,ite_eq_right ha,ht,WithTop.coe_le_coe]
      exact iff_of_false (WithTop.coe_lt_top t).not_ge h.not_ge
    rw [he]
    exact hh t
  · have he : {ω | clockTime T α v B ω ≤ t} =
        {ω | ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T} := by
      ext ω
      have ht : ClockRoot.hit T α v (ENNReal.ofReal B) ω ≤ t :=
        (ClockRoot.hit_le _).trans h
      change clockTime T α v B ω ≤ (t : WithTop ℝ≥0) ↔
        ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T
      by_cases ha : ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T
      · rw [clockTime,ite_eq_left ha]
        exact iff_of_true (WithTop.coe_le_coe.mpr ht) ha
      · rw [clockTime,ite_eq_right ha]
        exact iff_of_false (WithTop.coe_lt_top t).not_ge ha
    rw [he]
    exact F.mono h _ (measurableSet_le measurable_const (ClockRoot.accrued_past hv α T))

theorem first_stop [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hη : IsStoppingTime F η) (hv : Paths.PredictableField F.predictable v) :
    IsStoppingTime F (first η T α v B) :=
  hη.min (clockTime_stop hv)

theorem coe_end (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    (endTime T σ ω : WithTop ℝ≥0) = min (↑T) (σ ω) := by
  unfold endTime
  cases σ ω with
  | top =>
    change (↑(min T T) : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) ⊤
    rw [min_self,min_eq_left le_top]
  | coe t => exact WithTop.coe_min T t

theorem first_cap (ha : 0 ≤ α) (ω : Ω) :
    occ α v (first η T α v B) T ω univ ≤ ENNReal.ofReal B := by
  rw [occ_eq ha]
  by_cases he : ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T
  · have hk : ClockRoot.accrued α v ω (ClockRoot.hit T α v (ENNReal.ofReal B) ω) ≤
        ENNReal.ofReal B := ClockRoot.cap_B ω
    refine le_trans (ClockRoot.accrued_mono α v ω ?_) hk
    rw [← WithTop.coe_le_coe,coe_end,first,clockTime,ite_eq_left he]
    exact min_le_of_right_le (min_le_right _ _)
  · exact (ClockRoot.accrued_mono α v ω (min_le_left T _)).trans (lt_of_not_ge he).le

theorem first_cross (ha : 0 ≤ α) (hb : 0 < B) {ω : Ω}
    (hf : ClockRoot.accrued α v ω T ≠ ∞)
    (hm : ∀ t : ℝ≥0, η ω = t → t ≤ T → L ≤ mass (V t ω))
    (hs : first η T α v B ω ≤ T) :
    L ≤ mass (V (endTime T (first η T α v B) ω) ω) ∨
      B ≤ (occ α v (first η T α v B) T ω).real univ := by
  have ee : (endTime T (first η T α v B) ω : WithTop ℝ≥0) = first η T α v B ω := by
    rw [coe_end,min_eq_right hs]
  rcases le_total (η ω) (clockTime T α v B ω) with h|h
  · exact Or.inl (hm _ ((min_eq_left h).symm.trans ee.symm) (min_le_left T _))
  right
  have ht : clockTime T α v B ω ≤ T := (min_eq_right h).symm.le.trans hs
  have he : ENNReal.ofReal B ≤ ClockRoot.accrued α v ω T := by
    by_contra hn
    rw [clockTime,ite_eq_right hn] at ht
    exact (WithTop.coe_lt_top T).not_ge ht
  have et : endTime T (first η T α v B) ω = ClockRoot.hit T α v (ENNReal.ofReal B) ω := by
    apply WithTop.coe_injective
    rw [ee,first,min_eq_right h,clockTime,ite_eq_left he]
  rw [Measure.real_def,occ_eq ha,et]
  change B ≤ (ClockRoot.B T α v (ENNReal.ofReal B) ω).toReal
  rw [ClockRoot.B_min hf,min_eq_left he, ENNReal.toReal_ofReal hb.le]

theorem first_below {ω : Ω} (hc : IsCadlag (fun t => V t ω))
    (hm : ∀ t : ℝ≥0, ↑t < η ω → t ≤ T → mass (V t ω) < L) :
    ∀ s ∈ Ioc (0:ℝ) (endTime T (first η T α v B) ω : ℝ), pre V ω s ≤ L := by
  intro s hs
  have h : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have hS := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hη : (s.toNNReal : WithTop ℝ≥0) ≤ η ω := by
    refine (WithTop.coe_le_coe.mpr hS).trans ?_
    rw [coe_end,first]
    exact min_le_of_right_le (min_le_left _ _)
  have hT : s.toNNReal ≤ T := hS.trans (min_le_left _ _)
  have hc' : Continuous mass := by
    have eq : mass = fun ν => (ν.mass:ℝ) := by
      funext ν
      rw [mass, Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
    rw [eq]
    exact NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h⟩
  apply le_of_tendsto ((hc'.tendsto _).comp (hc.tendsto_nhdsLT_leftLim s.toNNReal))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t < s.toNNReal := ht
  exact (hm t ((WithTop.coe_lt_coe.mpr ht').trans_le hη) (ht'.le.trans hT)).le

theorem pre_meas {ω : Ω} (hc : IsCadlag (fun t => V t ω)) : Measurable (pre V ω) := by
  let g (t : ℝ≥0) := mass (V t ω)
  have hm : Continuous mass := by
    have eq : mass = fun ν => (ν.mass:ℝ) := by
      funext ν
      rw [mass,Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
    rw [eq]
    exact NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  have hg (s : ℝ≥0) : Tendsto g (𝓝[<] s)
      (𝓝 (mass (Function.leftLim (fun t => V t ω) s))) :=
    (hm.tendsto _).comp (hc.tendsto_nhdsLT_leftLim s)
  have hl : IsLeftContinuous g.leftLim := fun s =>
    (continuousWithinAt_leftLim_Iic (tendsto_leftLim_of_tendsto ⟨_,hg s⟩)).mono
      Iio_subset_Iic_self
  have eq : pre V ω = fun s : ℝ => g.leftLim s.toNNReal := by
    funext s
    unfold pre
    rcases eq_or_neBot (𝓝[<] s.toNNReal) with h|h
    · rw [leftLim_eq_of_eq_bot _ h,leftLim_eq_of_eq_bot _ h]
    · exact (leftLim_eq_of_tendsto (hg _)).symm
  rw [eq]
  exact hl.measurable.comp measurable_real_toNNReal

/-- Zero extension of the intensity past the stop gives a finite full
clock as a consequence of the cap, without imposing a full-clock moment. -/
theorem killed_finite (ha : 0 < α) {ω : Ω}
    (hk : ∀ t, endTime T (first η T α v B) ω < t → ∀ y, v t ω y = 0) :
    ClockRoot.accrued α v ω T ≠ ∞ := by
  let S := endTime T (first η T α v B) ω
  have hc : ClockRoot.accrued α v ω S ≤ ENNReal.ofReal B := by
    rw [← occ_eq ha.le]
    exact first_cap ha.le ω
  have he : ClockRoot.accrued α v ω S = ClockRoot.accrued α v ω T := by
    unfold ClockRoot.accrued
    rw [← ClockRoot.restrict_le_time (show S ≤ T from min_le_left _ _),
      ← lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
    apply lintegral_congr
    intro x
    by_cases hx : x.1 ≤ (S:ℝ)
    · exact indicator_of_mem (show x ∈ {z : ℝ × ℝ | z.1 ≤ (S:ℝ)} from hx) _
    · rw [indicator_of_notMem (show x ∉ {z : ℝ × ℝ | z.1 ≤ (S:ℝ)} from hx),
        Clock.power, hk x.1.toNNReal (lt_of_not_ge fun h =>
          hx (Real.toNNReal_le_iff_le_coe.mp h)) x.2,ENNReal.coe_zero,
        ENNReal.zero_rpow_of_pos ha]
  rw [← he]
  exact (hc.trans_lt ENNReal.ofReal_lt_top).ne

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
   {μ : FiniteMeasure ℝ} {b : Branch} {γ ε : ℝ} {J : Ω → List Hit}

/-- Finite interlacing data at the given mass stopping time η. The clock
stop, overshoot disjunction and pre-mass bound are all derived below.
The field is used only up to and including the combined stop. -/
structure Raw (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (μ : FiniteMeasure ℝ)
    (V : Paths.Process Ω) (v : Paths.Field Ω) (η : Ω → WithTop ℝ≥0)
    (J : Ω → List Hit) (α γ : ℝ) (b : Branch) (ε L B : ℝ) (T : ℝ≥0) : Prop where
  alpha : 1 < α ∧ α ≤ 2
  gamma : 1 / α ≤ γ ∧ γ < 1
  index : b.index = α * γ
  eps : 0 < ε ∧ ε ≤ 1
  level : 1 + mass μ < L
  budget : 0 < B
  start : ∀ᵐ ω ∂P, V 0 ω = μ
  adapted : Adapted F V
  predictable : Paths.PredictableField F.predictable v
  paths : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω)
  mass_stop : IsStoppingTime F η
  before_mass : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ↑t < η ω → t ≤ T → mass (V t ω) < L
  cross_mass : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, η ω = t → t ≤ T → L ≤ mass (V t ω)
  killed : ∀ᵐ ω ∂P, ∀ t, endTime T (first η T α v B) ω < t → ∀ y, v t ω y = 0
  density : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 (endTime T (first η T α v B) ω : ℝ)),
    (Function.leftLim (fun t => V t ω) s.toNNReal).toMeasure =
      Paths.densityMeasure (v s.toNNReal ω)
  marks : ∀ᵐ ω ∂P, ∀ i ∈ J ω, ε ≤ i.z ∧ b.index > 1
  arcs : ∀ᵐ ω ∂P, Trace (marginal (occ α v (first η T α v B) T ω)) (pre V ω) (b.drift ε)
    (endTime T (first η T α v B) ω) (mass (V (endTime T (first η T α v B) ω) ω)) 0 (mass μ) (J ω)
  rate : ∀ (h : Test), Good h → ∀ k : ℝ → ℝ, Measurable k → Integrable k (b.rate ε) →
    AEStronglyMeasurable (fun ω => useClock (occ α v (first η T α v B) T ω) (eval h V ω)) P ∧
    Integrable (fun ω => pay (eval h V ω) k (J ω)) P ∧
    (∫ ω, pay (eval h V ω) k (J ω) ∂P) =
      (∫ z, k z ∂b.rate ε) * (∫ ω, useClock (occ α v (first η T α v B) T ω) (eval h V ω) ∂P)

theorem Raw.stopped [F.IsRightContinuous]
    (x : Raw P F μ V v η J α γ b ε L B T) :
    Stopped P F μ V v (first η T α v B) J α γ b ε L B T := by
  have ha := zero_lt_one.trans x.alpha.1
  refine ⟨x.alpha,x.gamma,x.index,x.eps,x.level,x.budget,x.start,x.adapted,x.predictable,
    x.paths, first_stop x.mass_stop x.predictable, x.paths.mono (fun _ hc => pre_meas hc),
    ae_of_all _ (first_cap ha.le),?_,?_,x.marks,x.arcs,x.rate⟩
  · filter_upwards [x.paths,x.before_mass] with ω hc hm
    exact first_below hc hm
  · filter_upwards [x.killed,x.cross_mass] with ω hk hm
    exact first_cross ha.le x.budget (killed_finite ha hk) hm


/-- Initial-density specialization. All estimates follow from raw finite
interlacing and the pathwise tested absorbing heat equation. -/
theorem Raw.conclusions [F.IsRightContinuous] [IsProbabilityMeasure P]
    (x : Raw P F μ V v η J α γ b ε L B T)
    (hm : MildAt P μ V v (first η T α v B) J α b ε T)
    (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (_hc : HasCompactSupport f)
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y))) :
    let σ := first η T α v B
    IsStoppingTime F σ ∧
    (∫ ω, (ClockRoot.accrued α v ω (endTime T σ ω)).toReal ∂P) ≤
      (b.symbol 1 1)⁻¹ * exp L ∧
    P.real {ω | σ ω ≤ T} ≤ (∫ y, f y) / L + (b.symbol 1 1)⁻¹ * exp L / B ∧
    (∀ A, MeasurableSet A → Integrable (survive V σ T A) P ∧
      (∫ ω, survive V σ T A ω ∂P) ≤ (heat μ T).real A) ∧
    (∀ q r : ℝ, b.index < q → q < α → 0 ≤ r →
      0 ≤ r ^ b.index - b.symbol ε r ∧
      r ^ b.index - b.symbol ε r ≤ b.gapConst q * ε ^ (q - b.index) * r ^ q) := by
  have he : mass μ = ∫ y, f y := by
    rw [mass,Measure.real_def,hμ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf)
        hs.continuous.aestronglyMeasurable]
  have h := x.stopped
  refine ⟨h.stopping,?_,?_⟩
  · simpa only [Measure.real_def,occ_eq (zero_le_one.trans x.alpha.1.le)]
      using h.clock_mean
  · simpa only [he] using h.estimates hm

end G04.Dual
#print axioms G04.Dual.physical
#print axioms G04.Dual.first_stop
#print axioms G04.Dual.first_cap
#print axioms G04.Dual.first_cross
#print axioms G04.Dual.first_below
#print axioms G04.Dual.killed_finite
#print axioms G04.Dual.Raw.stopped
#print axioms G04.Dual.Raw.conclusions
