import Unified.DotTakeover.G04PreMassR4
open MeasureTheory Set Filter Unified Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Weights
open SourceR2 Recovery

variable {Ω : Type*} {V : Paths.Process Ω} {j : Index} {α ε B : ℝ}
    {v : Paths.Field Ω} {T : ℝ≥0} {σ η : Ω → WithTop ℝ≥0}
    {h : Test} {k : ℝ → ℝ} {ω : Ω}

def physicalHit (j : Index) (α : ℝ) (v : Paths.Field Ω) (ω : Ω) (p : Point) : Hit :=
  ⟨p.1,p.2.1,shift j α (v p.1 ω p.2.1) p.2.2⟩

def hits (j : Index) (α : ℝ) (v : Paths.Field Ω) (l : Ω → List Point) (ω : Ω) :=
  (l ω).map (physicalHit j α v ω)

def exactList (N : Measure Point) (L : List Point) (U : Set Point) : Prop :=
  L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ U ∧ N {p} ≠ 0) ∧ ∀ p ∈ L, N {p} = 1

theorem sum_atoms {L : List Point} {N : Measure Point} {U : Set Point}
    (hs : ∀ᵐ p ∂N, N {p} ≠ 0) (hl : exactList N L U)
    (g : Point → ℝ≥0∞) :
    (∫⁻ p, U.indicator g p ∂N) = (L.map g).sum := by
  classical
  let f (q : Point) := ({q} : Set Point).indicator (fun _ => g q)
  have eq : U.indicator g =ᵐ[N] (fun p => ∑ q ∈ L.toFinset, f q p) := by
    filter_upwards [hs] with p hp
    have he : p ∈ L.toFinset ↔ p ∈ U := by simp [hl.2.1,hp]
    by_cases hx : p ∈ U
    · rw [indicator_of_mem hx,Finset.sum_eq_single_of_mem p (he.mpr hx)]
      · simp [f]
      · intro q _ hq
        simp [f,Ne.symm hq]
    · rw [indicator_of_notMem hx,Finset.sum_eq_zero]
      intro q hq
      have : p ≠ q := by rintro rfl; exact hx (he.mp hq)
      simp [f,this]
  have hm (q : Point) (_ : q ∈ L.toFinset) : Measurable (f q) :=
    measurable_const.indicator (measurableSet_singleton _)
  rw [lintegral_congr_ae eq,lintegral_finsetSum _ hm,← List.sum_toFinset _ hl.1]
  refine Finset.sum_congr rfl fun q hq => ?_
  unfold f
  rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,
    hl.2.2 q (List.mem_toFinset.mp hq),mul_one]

theorem eval_nn (hh : Good h) (V : Paths.Process Ω) (ω : Ω) (s y : ℝ) :
    eval h V ω s y ∈ Icc (0:ℝ) 1 :=
  hh.2 _ measureReal_nonneg _ _

theorem pay_eq {L : List Point} {N : Measure Point}
    (hs : ∀ᵐ p ∂N, N {p} ≠ 0) (hc : IsCadlag (fun t => V t ω))
    (hh : Good h) (hn : ∀ z, 0 ≤ k z)
    (hl : exactList N L (Prod.mk ω ⁻¹' admitted j α v σ T (Ici ε))) :
    (∫⁻ p, paid j α ε v σ T (H h V) (fun z => ENNReal.ofReal (k z))
      (view (ω,p)) ∂N) = ENNReal.ofReal (pay (eval h V ω) k (L.map (physicalHit j α v ω))) := by
  classical
  let U := Prod.mk ω ⁻¹' admitted j α v σ T (Ici ε)
  let a (p : Point) := eval h V ω p.1 p.2.1 * k (physicalHit j α v ω p).z
  have hn' (p) : 0 ≤ a p := mul_nonneg (eval_nn hh V ω _ _).1 (hn _)
  let f (p : Point) := ENNReal.ofReal (a p)
  have eq (p : Point) :
      paid j α ε v σ T (H h V) (fun z => ENNReal.ofReal (k z)) (view (ω,p)) =
        U.indicator f p := by
    by_cases ht : p.1 ∈ Ioc 0 (endTime T σ ω)
    · by_cases hz : shift j α (v p.1 ω p.2.1) p.2.2 ∈ Ici ε
      · have hp : p ∈ U := ⟨ht,hz⟩
        simp only [paid,view,indicator_of_mem ht,indicator_of_mem hz,indicator_of_mem hp,
          H_eq hc, f, a, physicalHit, ENNReal.ofReal_mul (eval_nn hh V ω _ _).1]
      · have hp : p ∉ U := fun h => hz h.2
        simp only [paid,view,indicator_of_mem ht,indicator_of_notMem hz,indicator_of_notMem hp,
          mul_zero]
    · have hp : p ∉ U := fun h => ht h.1
      simp only [paid,view,indicator_of_notMem ht,indicator_of_notMem hp]
  simp_rw [eq]
  rw [sum_atoms hs hl]
  change (L.map f).sum = ENNReal.ofReal _
  rw [pay,List.map_map]
  change (L.map f).sum = ENNReal.ofReal (L.map a).sum
  rw [← List.sum_toFinset _ hl.1, ← List.sum_toFinset a hl.1,
    ENNReal.ofReal_sum_of_nonneg (fun p _ => hn' p)]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

def clockPay (α : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (h : Test) (V : Paths.Process Ω) (ω : Ω) :=
  ∫⁻ p, atReal (H h V) ω p ∂occ α v σ T ω


theorem clock_meas (j : Index) (he : 0 < ε) (hα : 0 < α)
    (hv : Paths.PredictableField F.predictable v)
    (hσ : IsStoppingTime F σ) (ha : Adapted F V) (hh : Good h) (T : ℝ≥0) :
    Measurable (clockPay α v σ T h V) := by
  let Z := ∫⁻ _z in Ici ε, (1:ℝ≥0∞) ∂marks j
  have ez : Z = marks j (Ici ε) := by simp [Z]
  have hf : Z ≠ ∞ := by
    have : IsFiniteMeasure ((Branch.stable j).rate ε) := Branch.rate_finite _ he
    have h := measure_lt_top ((Branch.stable j).rate ε) univ
    change (marks j).restrict (Ici ε) univ < ∞ at h
    rw [Measure.restrict_apply_univ] at h
    rw [ez]; exact h.ne
  have hp : Z ≠ 0 := by
    rw [ez]
    apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono Ioi_subset_Ici_self)
    rw [marks_above j he]
    exact ENNReal.ofReal_pos.mpr (div_pos (coefficient_pos j)
      (mul_pos (zero_lt_one.trans j.property.1) (Real.rpow_pos_of_pos he _)))
  let g := paid j α ε v σ T (H h V) (fun _ => 1)
  have hm : Measurable (fun z : Ω × Point => g (view z)) :=
    (paid_meas hv hσ (H_pred ha hh) measurable_const).comp (view_meas F)
  have eq : clockPay α v σ T h V =
      fun ω => Z⁻¹ * ∫⁻ p, g (view (ω,p)) ∂intensity j := by
    funext ω
    have e : (∫⁻ p, g (view (ω,p)) ∂intensity j) = Z * clockPay α v σ T h V ω :=
      section_eq j hα he hv hσ (H_pred ha hh) measurable_const hf T ω
    rw [e, ← mul_assoc,ENNReal.inv_mul_cancel hp hf, one_mul]
  rw [eq]
  exact measurable_const.mul hm.lintegral_prod_right'

omit [IsProbabilityMeasure P] m in
theorem clock_eq (hc : IsCadlag fun t => V t ω) (hh : Good h)
    (hf : IsFiniteMeasure (occ α v σ T ω)) :
    clockPay α v σ T h V ω =
      ENNReal.ofReal (useClock (occ α v σ T ω) (eval h V ω)) := by
    let f (p : ℝ × ℝ) := eval h V ω p.1 p.2
    have hm : Measurable f :=
      hh.1.comp (((pre_meas hc).comp measurable_fst).prodMk measurable_id)
    have hi : Integrable f (occ α v σ T ω) :=
      (integrable_const (1:ℝ)).mono hm.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f p from (eval_nn hh V ω _ _).1),
          norm_one]
        exact (eval_nn hh V ω _ _).2)
    rw [clockPay,useClock,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p =>
      (eval_nn hh V ω _ _).1)]
    apply lintegral_congr_ae
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ω] with p hp
    rw [atReal,H_eq hc,Real.coe_toNNReal _ hp.1.le]

theorem clock_finite (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω)) (hh : Good h)
    (hb : ∀ᵐ ω ∂P, occ α v σ T ω univ ≤ ENNReal.ofReal B) :
    (∫⁻ ω, clockPay α v σ T h V ω ∂P) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal B) ?_) ?_
  · filter_upwards [hb,hc] with ω hb' hc'
    apply le_trans _ hb'
    rw [clockPay,← lintegral_one]
    apply lintegral_mono_ae
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ω] with p hp
    rw [atReal,H_eq hc',Real.coe_toNNReal _ hp.1.le]
    exact ENNReal.ofReal_le_one.mpr (eval_nn hh V ω _ _).2
  simp

variable {l : Ω → List Point} (D : MarkedPRM j P F)

def listed (D : MarkedPRM j P F) (α ε : ℝ) (v : Paths.Field Ω)
    (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (l : Ω → List Point) :=
  ∀ᵐ ω ∂P, exactList (D.N ω) (l ω) (Prod.mk ω ⁻¹' admitted j α v σ T (Ici ε))

theorem nonneg_rate (he : 0 < ε) (hα : 0 < α)
    (hv : Paths.PredictableField F.predictable v)
    (hσ : IsStoppingTime F σ) (ha : Adapted F V)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω))
    (hb : ∀ᵐ ω ∂P, occ α v σ T ω univ ≤ ENNReal.ofReal B)
    (hl : listed D α ε v σ T l)
    (hh : Good h) (hk : Measurable k)
    (hi : Integrable k ((Branch.stable j).rate ε)) (hn : ∀ z, 0 ≤ k z) :
    AEStronglyMeasurable (fun ω => useClock (occ α v σ T ω) (eval h V ω)) P ∧
    Integrable (fun ω => pay (eval h V ω) k (hits j α v l ω)) P ∧
    (∫ ω, pay (eval h V ω) k (hits j α v l ω) ∂P) =
      (∫ z, k z ∂(Branch.stable j).rate ε) *
      (∫ ω, useClock (occ α v σ T ω) (eval h V ω) ∂P) := by
  let Q (ω : Ω) := useClock (occ α v σ T ω) (eval h V ω)
  let W (ω : Ω) := pay (eval h V ω) k (hits j α v l ω)
  let C := clockPay α v σ T h V
  let r := (Branch.stable j).rate ε
  have hr : (∫⁻ z, ENNReal.ofReal (k z) ∂r) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mp hi.hasFiniteIntegral
  have hm : Measurable C := clock_meas j he hα hv hσ ha hh T
  have hcQ : C =ᵐ[P] fun ω => ENNReal.ofReal (Q ω) := by
    filter_upwards [hc,hb] with ω hc' hb'
    exact clock_eq hc' hh ⟨hb'.trans_lt ENNReal.ofReal_lt_top⟩
  have Qn (ω : Ω) : 0 ≤ Q ω := integral_nonneg fun p => (eval_nn hh V ω _ _).1
  have Qm : AEStronglyMeasurable Q P := by
    apply hm.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [hcQ] with ω eq
    exact (congrArg ENNReal.toReal eq).trans (ENNReal.toReal_ofReal (Qn ω))
  have Wn (ω : Ω) : 0 ≤ W ω := by
    apply List.sum_nonneg
    intro a ha'
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha'
    exact mul_nonneg (eval_nn hh V ω _ _).1 (hn _)
  let X (ω : Ω) := ∫⁻ p, paid j α ε v σ T (H h V) (fun z => ENNReal.ofReal (k z))
    (view (ω,p)) ∂D.N ω
  obtain ⟨hx,hex⟩ := weighted D hα he hv hσ (H_pred ha hh) hk.ennreal_ofReal hr.ne T
  have e : X =ᵐ[P] fun ω => ENNReal.ofReal (W ω) := by
    filter_upwards [D.atomic_support,hc,hl] with ω hs' hc' hl'
    exact pay_eq hs' hc' hh hn hl'
  have Wm : AEStronglyMeasurable W P := by
    apply hx.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [e] with ω eq
    exact (congrArg ENNReal.toReal eq).trans (ENNReal.toReal_ofReal (Wn ω))
  have eq : (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) =
      (∫⁻ z, ENNReal.ofReal (k z) ∂r) * (∫⁻ ω, C ω ∂P) :=
    (lintegral_congr_ae e.symm).trans hex
  refine ⟨Qm,⟨Wm,(hasFiniteIntegral_iff_ofReal (ae_of_all _ Wn)).mpr
    (eq.trans_lt (ENNReal.mul_lt_top hr (clock_finite hc hh hb)))⟩,?_⟩
  change (∫ ω, W ω ∂P) = (∫ z, k z ∂r) * (∫ ω, Q ω ∂P)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ Wn) Wm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ Qn) Qm,eq,
    lintegral_congr_ae hcQ,ENNReal.toReal_mul]

omit m [IsProbabilityMeasure P] in
theorem pay_sub (h : ℝ → ℝ → ℝ) (p q : ℝ → ℝ) (L : List Hit) :
    pay h (fun z => p z - q z) L = pay h p L - pay h q L := by
  induction L with
  | nil => simp [pay]
  | cons x xs ih =>
    simp only [pay,List.map_cons,List.sum_cons,mul_sub] at ih ⊢
    rw [ih]; ring

/-- The entire rate field of Raw for a chronological list of the accepted
source points. No separate measurability or integrability of a payment
and no compensation assumption on the list. -/
theorem raw_rate [F.IsRightContinuous] (he : 0 < ε) (hα : 0 < α)
    (hv : Paths.PredictableField F.predictable v)
    (hη : IsStoppingTime F η) (ha : Adapted F V)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω))
    (hl : listed D α ε v (first η T α v B) T l) :
    ∀ (h : Test), Good h → ∀ k : ℝ → ℝ, Measurable k → Integrable k ((Branch.stable j).rate ε) →
    AEStronglyMeasurable
      (fun ω => useClock (occ α v (first η T α v B) T ω) (eval h V ω)) P ∧
    Integrable (fun ω => pay (eval h V ω) k (hits j α v l ω)) P ∧
    (∫ ω, pay (eval h V ω) k (hits j α v l ω) ∂P) =
      (∫ z, k z ∂(Branch.stable j).rate ε) *
      (∫ ω, useClock (occ α v (first η T α v B) T ω) (eval h V ω) ∂P) := by
  intro h hh k hk hi
  let p := fun z => max (k z) 0
  let q := fun z => max (-k z) 0
  have hip : Integrable p ((Branch.stable j).rate ε) := hi.pos_part
  have hiq : Integrable q ((Branch.stable j).rate ε) := hi.neg.pos_part
  have hb : ∀ᵐ ω ∂P, occ α v (first η T α v B) T ω univ ≤ ENNReal.ofReal B :=
    ae_of_all _ (first_cap hα.le)
  have g := fun {a : ℝ → ℝ} => @nonneg_rate Ω V j α ε B v T (first η T α v B)
    h a m P _ F l D he hα hv (first_stop hη hv) ha hc hb hl hh
  obtain ⟨hm,hp,ep⟩ := g (a:=p) (hk.max measurable_const) hip (fun _ => le_max_right _ _)
  obtain ⟨_,hq,eq⟩ := g (a:=q) (hk.neg.max measurable_const) hiq (fun _ => le_max_right _ _)
  have e : k = fun z => p z - q z := by
    funext z
    unfold p q
    rcases le_total (k z) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  refine ⟨hm,?_,?_⟩
  · rw [e]
    simp_rw [pay_sub]
    exact hp.sub hq
  · rw [e]
    simp_rw [pay_sub]
    rw [integral_sub hp hq,ep,eq,integral_sub hip hiq,sub_mul]

end G04.Dual.Weights
