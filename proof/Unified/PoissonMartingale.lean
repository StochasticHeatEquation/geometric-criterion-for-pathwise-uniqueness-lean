import Unified.PoissonPredictable
import SheTheorem.StoppedField
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

/-! Orthogonal projection of the terminal compensated integral onto the present
filtration is integration over the past. We use the deterministic restriction
and predictable stochastic interval lemmas from the signed project. -/

def untilSet (τ : Ω → WithTop ℝ≥0) : Set (Ω × Point) :=
  {p | 0 < p.2.1 ∧ (p.2.1 : WithTop ℝ≥0) ≤ τ p.1}

def stopped (τ : Ω → WithTop ℝ≥0) (f : Ω × Point → ℝ) :=
  (untilSet τ).indicator f

variable {τ σ : Ω → WithTop ℝ≥0} {f : Ω × Point → ℝ}

theorem untilMeas (hτ : IsStoppingTime F τ) : MeasurableSet (untilSet τ) :=
  (measurable_snd.fst.prodMk measurable_fst)
    (SheTheorem.predictable_le_ambient F _ (SheTheorem.predictable_stochasticInterval hτ))

theorem MarkedPredictable.stopped (h : MarkedPredictable F f) (hτ : IsStoppingTime F τ) :
    MarkedPredictable F (Stable.stopped τ f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.indicator h (measurable_fst (β := ℝ × ℝ) (SheTheorem.predictable_stochasticInterval hτ))

omit [IsProbabilityMeasure P] in
theorem stopped_memLp (hτ : IsStoppingTime F τ)
    (hf : MemLp f 2 (P.prod (intensity a))) :
    MemLp (stopped τ f) 2 (P.prod (intensity a)) :=
  hf.indicator (untilMeas hτ).nullMeasurableSet

omit m in
theorem stopped_stopped (hle : σ ≤ τ) :
    stopped σ (stopped τ f) = stopped σ f := by
  unfold stopped
  rw [indicator_indicator, inter_eq_self_of_subset_left
    (show untilSet σ ⊆ untilSet τ from fun p h => ⟨h.1, h.2.trans (hle p.1)⟩)]

namespace Block
variable (b : Block a F) (D : MarkedPRM a P F)

theorem cond_increment : P[b.increment D | F b.start] =ᵐ[P] 0 := by
  refine (condExp_indicator ((D.compensated_memLp b.cell).integrable one_le_two) b.known).trans ?_
  filter_upwards [D.cond_centered b.cell b.after] with ω hω
  by_cases he : ω ∈ b.event <;> simp [he, hω]

def clip (t : ℝ≥0) : Block a F :=
  ⟨b.start, b.event, b.known, b.cell.take {p | p.1 ≤ t}
    (measurableSet_le measurable_fst measurable_const), fun p hp => b.after p hp.1⟩

def tailBlock (t : ℝ≥0) : Block a F :=
  ⟨max b.start t, b.event, F.mono (le_max_left _ _) _ b.known, b.cell.take {p | t < p.1}
    (measurableSet_lt measurable_const measurable_fst),
    fun p hp => max_lt (b.after p hp.1) hp.2⟩

theorem clip_ae (t : ℝ≥0) :
    b.increment D =ᵐ[P] (b.clip t).increment D + (b.tailBlock t).increment D := by
  have he := D.split b.cell (b.clip t).cell (b.tailBlock t).cell
    (by unfold clip tailBlock Window.take; simp; grind)
    (by ext p; simp [clip, tailBlock, Window.take]; grind)
  filter_upwards [he] with ω hω
  simp only [increment, Pi.add_apply, show (b.clip t).event = b.event from rfl,
    show (b.tailBlock t).event = b.event from rfl]
  by_cases h : ω ∈ b.event <;> simp [h, hω]

theorem clip_meas (t : ℝ≥0) :
    AEStronglyMeasurable[F t] ((b.clip t).increment D) P := by
  by_cases h : b.start ≤ t
  · have hm : Measurable[F t] (D.compensated (b.clip t).cell) :=
      (show Measurable (fun n : ℕ => (n : ℝ) - (intensity a).real (b.clip t).cell.carrier)
        from .of_discrete).comp (D.past t _ fun _ hp => hp.2)
    exact (hm.indicator (F.mono h _ b.known)).aestronglyMeasurable
  have he : (b.clip t).cell.carrier = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact h ((b.after p hp.1).le.trans hp.2)
  apply (aestronglyMeasurable_const (b := (0 : ℝ))).congr
  filter_upwards [D.version (b.clip t).cell] with ω hω
  have hc : D.count (b.clip t).cell ω = 0 := by simpa [he] using hω.symm
  by_cases hE : ω ∈ (b.clip t).event <;> simp [increment, hE, MarkedPRM.compensated, hc, he]

theorem cond_clip (t : ℝ≥0) : P[b.increment D | F t] =ᵐ[P] (b.clip t).increment D := by
  have hp : t ≤ (b.tailBlock t).start := le_max_right _ _
  have ht0 : P[(b.tailBlock t).increment D | F t] =ᵐ[P] 0 := by
    refine (condExp_condExp_of_le (F.mono hp) (F.le _)).symm.trans ?_
    exact (condExp_congr_ae ((b.tailBlock t).cond_increment D)).trans (by simp)
  refine (condExp_congr_ae (b.clip_ae D t)).trans ((condExp_add
    (((b.clip t).increment_memLp D).integrable one_le_two)
    (((b.tailBlock t).increment_memLp D).integrable one_le_two) _).trans ?_)
  have he := condExp_of_aestronglyMeasurable' (F.le t) (b.clip_meas D t)
    (((b.clip t).increment_memLp D).integrable one_le_two)
  exact (he.add ht0).trans (by simp)

end Block

open SheTheorem (restrictL2 restrictL2_ae continuous_restrictL2)

private def mask {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    (h : MeasurableSet B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ where
  toFun := restrictL2 h
  map_add' g k := by
    apply Lp.ext
    filter_upwards [restrictL2_ae h (g+k), Lp.coeFn_add g k,
      Lp.coeFn_add (restrictL2 h g) (restrictL2 h k), restrictL2_ae h g,
      restrictL2_ae h k] with x hv ha hr hg hk
    rw [hv,hr]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ha, Pi.add_apply, Pi.add_apply, hg, hk, indicator_of_mem hx, indicator_of_mem hx]
    · simp [hx,hg,hk]
  map_smul' r g := by
    apply Lp.ext
    filter_upwards [restrictL2_ae h (r • g), Lp.coeFn_smul r g,
      Lp.coeFn_smul r (restrictL2 h g), restrictL2_ae h g] with x hv ha hr hg
    rw [RingHom.id_apply, hv,hr]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ha, Pi.smul_apply, Pi.smul_apply, hg, indicator_of_mem hx]
    · simp [hx,hg]
  cont := continuous_restrictL2 h

private theorem mask_clip (b : Block a F) (t : ℝ≥0) :
    mask (untilMeas (isStoppingTime_const F t)) (b.fieldClass P) = (b.clip t).fieldClass P := by
  apply Lp.ext
  refine (restrictL2_ae (untilMeas (isStoppingTime_const F t)) (b.fieldClass P)).trans ?_
  have hb (c : Block a F) : (c.fieldClass P : Ω × Point → ℝ) =ᵐ[P.prod (intensity a)]
      (c.event ×ˢ c.cell.carrier).indicator (fun _ => 1) := indicatorConstLp_coeFn
  refine (hb b).indicator.trans (EventuallyEq.trans ?_ (hb (b.clip t)).symm)
  apply Eventually.of_forall
  intro p
  rw [indicator_indicator]
  have he : untilSet (fun _ : Ω => (t : WithTop ℝ≥0)) ∩ (b.event ×ˢ b.cell.carrier) =
      ((b.clip t).event ×ˢ (b.clip t).cell.carrier) := by
    ext ⟨ω,q⟩
    simp only [untilSet, mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe, mem_prod,
      Block.clip, Window.take]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,
      fun h => ⟨⟨lt_of_le_of_lt bot_le (b.after _ h.2.1),h.2.2⟩, h.1,h.2.1⟩⟩
  rw [he]

namespace MarkedPRM
variable (D : MarkedPRM a P F)

private def project (P : Measure Ω) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (lpMeas ℝ ℝ (F t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.le t))

private theorem project_ae (t : ℝ≥0) (g : Lp ℝ 2 P) :
    (project P F t g : Ω → ℝ) =ᵐ[P] P[(g : Ω → ℝ) | F t] := by
  have h := (Lp.memLp g).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le t)
  rw [Lp.toLp_coeFn] at h
  exact h

private theorem project_block (b : Block a F) (t : ℝ≥0) :
    project P F t (b.incrementClass D) = (b.clip t).incrementClass D := by
  apply Lp.ext
  exact (project_ae _ _).trans ((condExp_congr_ae (b.increment_memLp D).coeFn_toLp).trans
    ((b.cond_clip D t).trans ((b.clip t).increment_memLp D).coeFn_toLp.symm))

private def truncation (a : Index) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    (elementary a P F).topologicalClosure →L[ℝ] (elementary a P F).topologicalClosure := by
  let S := (elementary a P F).topologicalClosure
  let M : Lp ℝ 2 (P.prod (intensity a)) →L[ℝ] Lp ℝ 2 (P.prod (intensity a)) :=
    mask (untilMeas (isStoppingTime_const F t))
  have he : S ≤ S.comap M.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage M.continuous)
    rintro _ ⟨b,rfl⟩
    change M (b.fieldClass P) ∈ S
    rw [show M (b.fieldClass P) = _ from mask_clip b t]
    exact ((b.clip t).inClosure P).property
  exact (M.comp S.subtypeL).codRestrict S (fun v => he v.property)

private theorem truncation_block (b : Block a F) (t : ℝ≥0) :
    truncation a P F t (b.inClosure P) = (b.clip t).inClosure P :=
  Subtype.ext (mask_clip b t)

private theorem extend_identity
    (Y : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P)
    (M : (elementary a P F).topologicalClosure →L[ℝ] (elementary a P F).topologicalClosure)
    (h : ∀ b : Block a F, Y (D.integralL2 (b.inClosure P)) = D.integralL2 (M (b.inClosure P)))
    (x : (elementary a P F).topologicalClosure) :
    Y (D.integralL2 x) = D.integralL2 (M x) := by
  have dense : DenseRange (Submodule.inclusion (elementary a P F).le_topologicalClosure) :=
    (denseRange_inclusion_iff subset_closure).2 subset_rfl
  refine dense.induction_on
    (p := fun z => Y (D.integralL2 z) = D.integralL2 (M z))
    x (isClosed_eq (Y.continuous.comp D.integralL2.continuous)
      (D.integralL2.continuous.comp M.continuous)) ?_
  rintro ⟨v,hv⟩
  let inc := Submodule.inclusion (elementary a P F).le_topologicalClosure
  let L := (Y.comp D.integralL2.toContinuousLinearMap).toLinearMap.comp inc
  let R := (D.integralL2.toContinuousLinearMap.comp M).toLinearMap.comp inc
  unfold elementary at hv
  refine Submodule.span_induction (p := fun z hz => L ⟨z,hz⟩ = R ⟨z,hz⟩) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨b,rfl⟩
    exact h b
  · change L 0 = R 0
    simp
  · intro v w hv hw h k
    change L (⟨v,hv⟩ + ⟨w,hw⟩) = R (⟨v,hv⟩ + ⟨w,hw⟩)
    rw [map_add, map_add, h, k]
  · intro c v hv h
    change L (c • ⟨v,hv⟩) = R (c • ⟨v,hv⟩)
    rw [map_smul, map_smul, h]

private theorem projection_commutes (t : ℝ≥0) (x : (elementary a P F).topologicalClosure) :
    project P F t (D.integralL2 x) = D.integralL2 (truncation a P F t x) := by
  refine D.extend_identity _ _ (fun b => ?_) x
  rw [truncation_block, integralL2_block, integralL2_block, project_block]

variable (h : MarkedPredictable F f) (hf : MemLp f 2 (P.prod (intensity a)))

/-- A version defined separately at deterministic times. -/
def process (t : ℝ≥0) : Ω → ℝ := P[(D.predictableIntegral h hf : Ω → ℝ) | F t]

theorem process_martingale : Martingale (D.process h hf) F P :=
  martingale_condExp _ _ _

/-- The above version is the integral up to t, on the given filtration. -/
theorem process_ae (t : ℝ≥0) :
    D.process h hf t =ᵐ[P]
      (D.predictableIntegral (h.stopped (isStoppingTime_const F t))
        (stopped_memLp (isStoppingTime_const F t) hf) : Ω → ℝ) := by
  let x : (elementary a P F).topologicalClosure := ⟨hf.toLp f, h.mem_closure hf⟩
  have eq : truncation a P F t x =
      ⟨_,(h.stopped (isStoppingTime_const F t)).mem_closure
        (stopped_memLp (isStoppingTime_const F t) hf)⟩ := by
    apply Subtype.ext
    apply Lp.ext
    exact (restrictL2_ae (untilMeas (isStoppingTime_const F t)) (hf.toLp f)).trans
      (hf.coeFn_toLp.indicator.trans (stopped_memLp (isStoppingTime_const F t) hf).coeFn_toLp.symm)
  refine (project_ae (F := F) t (D.integralL2 x)).symm.trans ?_
  rw [D.projection_commutes, eq]
  exact EventuallyEq.rfl

theorem process_zero : D.process h hf 0 =ᵐ[P] 0 := by
  refine (D.process_ae h hf 0).trans ?_
  have he : stopped (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) f = 0 := by
    funext p
    exact indicator_of_notMem (show p ∉ untilSet (fun _ : Ω => ((0:ℝ≥0) : WithTop ℝ≥0)) from
      fun hp => hp.1.not_ge (WithTop.coe_le_coe.mp hp.2)) _
  have hz : (⟨_, (h.stopped (isStoppingTime_const F 0)).mem_closure
      (stopped_memLp (isStoppingTime_const F 0) hf)⟩ : (elementary a P F).topologicalClosure) = 0 := by
    apply Subtype.ext
    apply Lp.ext
    exact (stopped_memLp (isStoppingTime_const F 0) hf).coeFn_toLp.trans
      (he ▸ (Lp.coeFn_zero ℝ 2 (P.prod (intensity a))).symm)
  unfold predictableIntegral
  rw [hz, map_zero]
  exact Lp.coeFn_zero _ _ _

theorem process_isometry (t : ℝ≥0) :
    (∫ ω, D.process h hf t ω ^ 2 ∂P) =
      ∫ p in untilSet (fun _ => (t : WithTop ℝ≥0)), f p ^ 2 ∂P.prod (intensity a) := by
  refine (integral_congr_ae ((D.process_ae h hf t).mono
    (fun ω hω => congrArg (· ^ 2) hω))).trans ?_
  rw [predictable_isometry, ← integral_indicator (untilMeas (isStoppingTime_const F t))]
  apply integral_congr_ae
  filter_upwards with p
  unfold stopped
  simp only [indicator]
  split <;> simp

end MarkedPRM

variable {E : Set Ω} {s : ℝ≥0}

def futureSet (s : ℝ≥0) (E : Set Ω) : Set (Ω × Point) :=
  {p | s < p.2.1 ∧ p.1 ∈ E}

theorem futureSet_meas (hE : MeasurableSet[F s] E) : MeasurableSet (futureSet s E) :=
  (measurableSet_lt measurable_const measurable_snd.fst).inter (measurable_fst (F.le _ _ hE))

theorem MarkedPredictable.futureSet (h : MarkedPredictable F f) (hE : MeasurableSet[F s] E) :
    MarkedPredictable F ((Stable.futureSet s E).indicator f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.indicator h (measurable_fst (β := ℝ × ℝ) (measurableSet_predictable_Ioi_prod hE))

def Block.localize (b : Block a F) (hE : MeasurableSet[F s] E) : Block a F :=
  { b.tailBlock s with
    event := E ∩ b.event
    known := (F.mono (le_max_right _ _) _ hE).inter (b.tailBlock s).known }

private theorem mask_local (b : Block a F) (hE : MeasurableSet[F s] E) :
    mask (futureSet_meas hE) (b.fieldClass P) = (b.localize hE).fieldClass P := by
  apply Lp.ext
  refine (restrictL2_ae (futureSet_meas hE) (b.fieldClass P)).trans ?_
  have hb (c : Block a F) : (c.fieldClass P : Ω × Point → ℝ) =ᵐ[P.prod (intensity a)]
      (c.event ×ˢ c.cell.carrier).indicator (fun _ => 1) := indicatorConstLp_coeFn
  refine (hb b).indicator.trans (EventuallyEq.trans ?_ (hb (b.localize hE)).symm)
  apply Eventually.of_forall
  intro p
  rw [indicator_indicator]
  have he : futureSet s E ∩ (b.event ×ˢ b.cell.carrier) =
      ((b.localize hE).event ×ˢ (b.localize hE).cell.carrier) := by
    ext ⟨ω,q⟩
    simp [futureSet, Block.localize, Block.tailBlock, Window.take]
    tauto
  rw [he]

namespace MarkedPRM
variable (D : MarkedPRM a P F)

private def localRestriction (a : Index) (P : Measure Ω) [IsProbabilityMeasure P]
    (hE : MeasurableSet[F s] E) :
    (elementary a P F).topologicalClosure →L[ℝ] (elementary a P F).topologicalClosure := by
  let S := (elementary a P F).topologicalClosure
  let M : Lp ℝ 2 (P.prod (intensity a)) →L[ℝ] Lp ℝ 2 (P.prod (intensity a)) :=
    mask (futureSet_meas hE)
  have he : S ≤ S.comap M.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage M.continuous)
    rintro _ ⟨b,rfl⟩
    change M (b.fieldClass P) ∈ S
    rw [show M (b.fieldClass P) = _ from mask_local b hE]
    exact ((b.localize hE).inClosure P).property
  exact (M.comp S.subtypeL).codRestrict S (fun v => he v.property)

private theorem local_block (b : Block a F) (hE : MeasurableSet[F s] E) :
    localRestriction a P hE (b.inClosure P) = (b.localize hE).inClosure P :=
  Subtype.ext (mask_local b hE)

private theorem local_output (b : Block a F) (hE : MeasurableSet[F s] E) :
    mask (F.le s _ hE) (b.incrementClass D - project P F s (b.incrementClass D)) =
      (b.localize hE).incrementClass D := by
  rw [D.project_block]
  apply Lp.ext
  refine (restrictL2_ae (F.le s _ hE) _).trans ?_
  have hh : ((b.incrementClass D - (b.clip s).incrementClass D : Lp ℝ 2 P) : Ω → ℝ)
      =ᵐ[P] (b.tailBlock s).increment D := by
    refine (Lp.coeFn_sub _ _).trans (((b.increment_memLp D).coeFn_toLp.sub
      ((b.clip s).increment_memLp D).coeFn_toLp).trans ?_)
    filter_upwards [b.clip_ae D s] with ω hω
    simp only [Pi.sub_apply, hω, Pi.add_apply, add_sub_cancel_left]
  refine hh.indicator.trans (EventuallyEq.trans ?_ ((b.localize hE).increment_memLp D).coeFn_toLp.symm)
  apply Eventually.of_forall
  intro ω
  unfold Block.increment
  rw [indicator_indicator]
  rfl

theorem integral_future_event (h : MarkedPredictable F f)
    (hf : MemLp f 2 (P.prod (intensity a))) (hE : MeasurableSet[F s] E) :
    (D.predictableIntegral (h.futureSet hE)
      (hf.indicator (futureSet_meas hE).nullMeasurableSet) : Ω → ℝ) =ᵐ[P]
      E.indicator (fun ω => D.predictableIntegral h hf ω - D.process h hf s ω) := by
  let x : (elementary a P F).topologicalClosure := ⟨hf.toLp f, h.mem_closure hf⟩
  let L := (mask (μ := P) (F.le s _ hE)).comp
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - project P F s)
  have hblock (b : Block a F) :
      L (D.integralL2 (b.inClosure P)) = D.integralL2 (localRestriction a P hE (b.inClosure P)) := by
    rw [local_block, integralL2_block, integralL2_block]
    exact D.local_output b hE
  have eq : localRestriction a P hE x =
      ⟨_,(h.futureSet hE).mem_closure (hf.indicator (futureSet_meas hE).nullMeasurableSet)⟩ := by
    apply Subtype.ext
    apply Lp.ext
    exact (restrictL2_ae (futureSet_meas hE) (hf.toLp f)).trans
      (hf.coeFn_toLp.indicator.trans (hf.indicator (futureSet_meas hE).nullMeasurableSet).coeFn_toLp.symm)
  unfold predictableIntegral
  rw [← eq, ← D.extend_identity L _ hblock]
  refine (restrictL2_ae (F.le s _ hE) (D.integralL2 x - project P F s (D.integralL2 x))).trans ?_
  exact ((Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (project_ae s _))).indicator

end MarkedPRM
end Unified.Stable
#print axioms Unified.Stable.MarkedPRM.process_martingale
#print axioms Unified.Stable.MarkedPRM.process_ae
#print axioms Unified.Stable.MarkedPRM.process_zero
#print axioms Unified.Stable.MarkedPRM.process_isometry
#print axioms Unified.Stable.MarkedPRM.integral_future_event
