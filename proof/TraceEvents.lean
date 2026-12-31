import SpliceLaw
import Actual.DensityEstimates

/- A conditional first moment on the original probability space. Restrict
the Walsh or compensated integrand to a deterministic past event after
time s, then use the verified finite-clock centering theorem. -/
open MeasureTheory Unified SheTheorem Set Filter SHEClosed.Actual Unified.Gaussian
open scoped NNReal ENNReal Topology
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {M : ℝ≥0 → Ω → ℝ} {T s : ℝ≥0} {E : Set Ω} {α : ℝ}

theorem pastClock (ha : 0 ≤ α) (s : ℝ≥0) (E : Set Ω)
    (fin : (∫⁻ w, Tail.clock α 0 T H w ∂P) ≠ ∞) :
    (∫⁻ w, Tail.clock α 0 T (pastField H s E) w ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top fin (lintegral_mono fun w => lintegral_mono fun t =>
    lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ ha)
  unfold pastField
  simp only [indicator]
  split_ifs <;> simp

theorem pastChoice (st : s ≤ T) (me : MeasurableSet[F s] E) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) ∧
      (∀ w ∈ E, τ w = s) ∧ (∀ w ∉ E, τ w = T) := by
  classical
  let τ := fun w => if w ∈ E then s else T
  refine ⟨τ,?_,fun w hw => ite_eq_left hw,fun w hw => ite_eq_right hw⟩
  intro r
  by_cases h : T ≤ r
  · have e : {w | (τ w : WithTop ℝ≥0) ≤ r} = univ := by
      apply eq_univ_of_forall
      intro w
      exact WithTop.coe_le_coe.mpr (by unfold τ; split <;> solve | exact st.trans h | exact h)
    rw [e]
    exact MeasurableSet.univ
  by_cases k : s ≤ r
  · have e : {w | (τ w : WithTop ℝ≥0) ≤ r} = E := by
      ext w
      change (τ w:WithTop ℝ≥0) ≤ (r:WithTop ℝ≥0) ↔ w ∈ E
      rw [WithTop.coe_le_coe]
      by_cases hw : w ∈ E <;> simp [τ,hw,k,h]
    rw [e]
    exact F.mono k _ me
  have e : {w | (τ w : WithTop ℝ≥0) ≤ r} = ∅ := by
    ext w
    change (τ w:WithTop ℝ≥0) ≤ (r:WithTop ℝ≥0) ↔ w ∈ (∅ : Set Ω)
    rw [WithTop.coe_le_coe]
    by_cases hw : w ∈ E <;> simp [τ,hw,k,h]
  rw [e]
  exact @MeasurableSet.empty Ω (F r)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem walshPastMean (p : PredictableField F H) (i : LocallySquareIntegrable P H)
    (fin : (∫⁻ w, Tail.clock 2 0 T H w ∂P) ≠ ∞)
    (e : ∀ᵐ w ∂P, ∀ t, M t w = Real.sqrt 2 * localIntegral W p i t w)
    (st : s ≤ T) (me : MeasurableSet[F s] E) :
    (∫ w in E, M T w - M s w ∂P) = 0 := by
  rw [← integral_indicator (F.le _ _ me)]
  refine white_mean (W:=W) (M:=fun t => E.indicator fun w => M t w-M s w)
    (pastField_pred p me) (pastField_local i s E) (pastClock (by norm_num) _ _ fin) ?_
  filter_upwards [e,localIntegral_event W p i st me] with w ew hw
  by_cases hw' : w ∈ E <;> simp [hw,hw',ew,mul_sub]

open Unified.Stable

theorem jumpPastMean (p : PredictableField F H) (ad : Adapted F M)
    (fin : (∫⁻ w, Tail.clock a.val 0 T H w ∂P) ≠ ∞)
    (i : Compensated D (markedSlice (fun w t y => H t w y) 0 T univ) M)
    (st : s ≤ T) (me : MeasurableSet[F s] E) :
    (∫ w in E, M T w - M s w ∂P) = 0 := by
  obtain ⟨τ,stop,h,k⟩ := pastChoice st me
  have eq : (later τ).indicator (markedSlice (fun w t y => H t w y) 0 T univ) =
      markedSlice (fun w t y => pastField H s E t w y) 0 T univ := by
    funext z
    by_cases he : z.1 ∈ E
    · simp only [later,markedSlice,indicator,mem_ofPred_eq,h _ he,pastField,
        mem_prod,mem_Ioi,he, and_true]
      split_ifs <;> simp_all only [zero_mul]
    · have hh := k _ he
      simp only [later,markedSlice,indicator,mem_ofPred_eq,hh,pastField,mem_prod,he,and_false,
        ite_false,zero_mul,mem_inter_iff,mem_univ,true_and,mem_preimage,mem_Ioc]
      split_ifs <;> grind
  have j := i.after_stop stop
  rw [eq] at j
  have f : (fun w => M T w - M (min (τ w) T) w) = E.indicator (fun w => M T w - M s w) := by
    funext w
    by_cases hw : w ∈ E
    · simp [hw,h _ hw,min_eq_left st]
    simp [hw,k _ hw]
  have m' : Measurable (fun w => M T w - M (min (τ w) T) w) := by
    rw [f]
    exact ((ad.measurable (i:=T)).sub (ad.measurable (i:=s))).indicator (F.le _ _ me)
  rw [← integral_indicator (F.le _ _ me),← f]
  exact jump_mean (H:=pastField H s E) (pastField_pred p me)
    (pastClock (zero_le_one.trans a.property.1.le) _ _ fin) j m'

variable {X : Paths.Process Ω} {u : Paths.Field Ω} {γ x : ℝ} {μ : FiniteMeasure ℝ}

noncomputable def centeredTrace (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∀ x, ∃ M, Trace P F μ X T x M ∧
    ∀ s ≤ T, ∀ E, MeasurableSet[F s] E → (∫ w in E, M T w - M s w ∂P) = 0

theorem gaussianCenteredTrace (h : Gaussian.WeakSolution W γ μ X u) : centeredTrace P F μ X := by
  intro T ht x
  obtain ⟨M,j,hp,hi,he⟩ := gaussian_trace h ht x
  have hc := terminal_clock h.paths (by norm_num) le_rfl h.admissible.1 h.admissible.2
    (whiteC_ne _) (weak_gaussian_mass h) (weak_gaussian_strips h le_rfl) ht x
  exact ⟨M,j,fun _ st _ me => walshPastMean hp hi hc he st me⟩

theorem stableCenteredTrace (h : Stable.LocalWeakSolution D γ μ X u) : centeredTrace P F μ X := by
  intro T ht x
  obtain ⟨M,j,hi⟩ := stable_trace h ht x
  have hc := terminal_clock h.paths a.property.1 a.property.2.le h.admissible.1 h.admissible.2
    (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) ht x
  have hp : PredictableField F (probe u γ T x T) :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas T x)
  have he := probe_mark u γ T x T
  simp only [Real.inner_apply,one_mul] at he
  exact ⟨M,j,fun _ st _ me => jumpPastMean (D:=D) hp j.adapted hc (by rw [he]; exact hi) st me⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem traceProjection (ad : Adapted F X) (ctr : centeredTrace P F μ X) (ht : 0 < T)
    (st : s < T) (x : ℝ) :
    Integrable (fun w => (profile X ht x w : ℝ)) P ∧
      P[fun w => (profile X ht x w : ℝ) | F s] =ᵐ[P] back X T x s := by
  obtain ⟨M,j,c⟩ := ctr T ht x
  let Y := HeatStart.evolve μ T x
  have i : Integrable (fun w => (profile X ht x w : ℝ)) P :=
    ((integrable_const Y).add (j.integrable le_rfl)).congr (j.profile_ae ht).symm
  have b : Integrable (back X T x s) P :=
    ((integrable_const Y).add (j.integrable st.le)).congr (j.heat s st).symm
  have mb : Measurable[F s] (back X T x s) :=
    (atRight (g:=fun ν => HeatStart.evolve ν (T-s : ℝ))
      (shiftedMeas (sub_pos.mpr (NNReal.coe_lt_coe.mpr st))) x).comp (ad s)
  refine ⟨i,EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) i
    (fun _ _ _ => b.integrableOn) ?_ mb.aestronglyMeasurable)⟩
  intro E me _
  have q := c s st.le E me
  rw [integral_sub (j.integrable le_rfl).integrableOn (j.integrable st.le).integrableOn] at q
  rw [integral_congr_ae (ae_restrict_of_ae (j.heat s st)),
    integral_congr_ae (ae_restrict_of_ae (j.profile_ae ht))]
  unfold endpoint
  rw [integral_add (integrable_const _) (j.integrable st.le).integrableOn,
    integral_add (integrable_const _) (j.integrable le_rfl).integrableOn,sub_eq_zero.mp q]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem traceHeat (ad : Adapted F X) (ctr : centeredTrace P F μ X) : backwardHeat P F X := by
  intro a d r z ha hd hr
  let T := (a+d+r).toNNReal
  let b := (a+d).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr (by positivity)
  have ab : a.toNNReal ≤ b := Real.toNNReal_le_toNNReal (by linarith)
  have bt : b < T := (NNReal.coe_lt_coe).mp (by
    unfold b T
    rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)]
    linarith)
  have ea : (T : ℝ) - a.toNNReal = d+r := by
    unfold T
    rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ ha]
    ring
  have eb : (T : ℝ) - b = r := by
    unfold T b
    rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)]
    ring
  have p := (traceProjection ad ctr ht (ab.trans_lt bt) z).2
  have q := (traceProjection ad ctr ht bt z).2
  unfold back at p q
  rw [ea] at p
  rw [eb] at q
  exact ⟨integrable_condExp.congr q,(condExp_congr_ae q.symm).trans
    ((condExp_condExp_of_le (F.mono ab) (F.le b)).trans p)⟩

theorem gaussianBackwardHeat (h : Gaussian.WeakSolution W γ μ X u) : backwardHeat P F X :=
  traceHeat h.paths.adapted (gaussianCenteredTrace h)

theorem stableBackwardHeat (h : Stable.LocalWeakSolution D γ μ X u) : backwardHeat P F X :=
  traceHeat h.paths.adapted (stableCenteredTrace h)

end CriticalGeometry
