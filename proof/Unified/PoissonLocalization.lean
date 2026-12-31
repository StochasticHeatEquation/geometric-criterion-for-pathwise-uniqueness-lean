import Unified.PoissonMartingale
import SheTheorem.StoppingApproximation

/-!
Stopping the marked integral by cutting its integrand on (0,τ].
The upper approximations and deterministic convergence strategy are from
SheTheorem.StoppingApproximation, ae4f831b2135af23f32fa37b850ce843a59cafef
of mdramdani898-lab/she-pathwise-uniqueness-lean (Apache-2.0). Here the
integrating measure is P times the marked intensity. The stopping identity
on {t ≤ τ} requires no sample continuity or process regularization.
-/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace
open SheTheorem (upperStop upperStop_isStoppingTime upperStop_ge upperStop_tendsto)
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {f g : Ω × Point → ℝ} {τ σ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- Convergence from above includes the stopping graph, even when
an integrand is evaluated on the graph of a jump time. -/
theorem stopped_tendsto (hf : MemLp f 2 (P.prod (intensity a)))
    {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (hρ : ∀ n, IsStoppingTime F (ρ n))
    (hle : ∀ n, τ ≤ ρ n) (hl : ∀ ω, Tendsto (fun n => ρ n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => (stopped_memLp (hρ n) hf).toLp _) atTop
      (𝓝 ((stopped_memLp hτ hf).toLp _)) := by
  let ν := P.prod (intensity a)
  let g := stopped τ f
  let u := fun n => stopped (ρ n) f
  have hg : MemLp g 2 ν := stopped_memLp hτ hf
  have hu (n) : MemLp (u n) 2 ν := stopped_memLp (hρ n) hf
  have hlim : Tendsto (fun n => ∫ p, (u n p - g p)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun n => ((hu n).sub hg).integrable_sq.1)
      hf.integrable_sq (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · simp only [u, g, stopped, indicator]
      split_ifs <;> simp [sq_nonneg]
    · apply tendsto_const_nhds.congr'
      by_cases h : (p.2.1 : WithTop ℝ≥0) ≤ τ p.1
      · filter_upwards with n
        have he := h.trans (hle n p.1)
        simp only [u,g,stopped,untilSet,indicator,mem_ofPred_eq]
        split_ifs <;> simp <;> grind
      · filter_upwards [(hl p.1).eventually (gt_mem_nhds (lt_of_not_ge h))] with n hn
        simp only [u,g,stopped,untilSet,indicator,mem_ofPred_eq]
        split_ifs <;> simp <;> grind
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simp only [Real.sqrt_zero] at h
  apply h.congr
  intro n
  have he : ‖(hu n).toLp _ - hg.toLp _‖ ^ 2 = ∫ p, (u n p - g p)^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((hu n).sub hg).coeFn_toLp] with p hp
    simp [hp,sq]
  change Real.sqrt (∫ p, (u n p - g p)^2 ∂ν) = _
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

namespace MarkedPRM
variable (D : MarkedPRM a P F)
variable (h : MarkedPredictable F f) (hf : MemLp f 2 (P.prod (intensity a)))

theorem integral_congr (k : MarkedPredictable F g) (hg : MemLp g 2 (P.prod (intensity a)))
    (he : f =ᵐ[P.prod (intensity a)] g) :
    D.predictableIntegral h hf = D.predictableIntegral k hg := by
  unfold predictableIntegral
  exact congrArg D.integralL2 (Subtype.ext (MemLp.toLp_congr hf hg he))

theorem integral_stop_tendsto {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) (hρ : ∀ n, IsStoppingTime F (ρ n))
    (hle : ∀ n, τ ≤ ρ n) (hl : ∀ ω, Tendsto (fun n => ρ n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => D.predictableIntegral (h.stopped (hρ n)) (stopped_memLp (hρ n) hf))
      atTop (𝓝 (D.predictableIntegral (h.stopped hτ) (stopped_memLp hτ hf))) := by
  exact (D.integralL2.continuous.tendsto _).comp
    (tendsto_subtype_rng.mpr (stopped_tendsto hf hτ hρ hle hl) :
      Tendsto (fun n => (⟨_,(h.stopped (hρ n)).mem_closure (stopped_memLp (hρ n) hf)⟩ :
        (elementary a P F).topologicalClosure)) atTop
        (𝓝 ⟨_, (h.stopped hτ).mem_closure (stopped_memLp hτ hf)⟩))

theorem process_stopped_ae (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    D.process (h.stopped hτ) (stopped_memLp hτ hf) t =ᵐ[P]
      (D.predictableIntegral (h.stopped (hτ.min_const t))
        (stopped_memLp (hτ.min_const t) hf) : Ω → ℝ) := by
  refine (D.process_ae _ _ _).trans ?_
  rw [D.integral_congr _ _ (h.stopped (hτ.min_const t))
    (stopped_memLp (hτ.min_const t) hf) ?_]
  apply Eventually.of_forall
  intro p
  simp only [stopped,untilSet,indicator,mem_ofPred_eq,le_min_iff]
  split_ifs <;> grind

private theorem step_identity (k : MarkedPredictable F g)
    (hg : MemLp g 2 (P.prod (intensity a)))
    {q : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[F q] A)
    (he : g = f - (futureSet q A).indicator f) :
    ∀ᵐ ω ∂P, ω ∉ A → D.predictableIntegral k hg ω = D.predictableIntegral h hf ω := by
  let hx := hf.indicator (futureSet_meas hA).nullMeasurableSet
  have eq : D.predictableIntegral k hg =
      D.predictableIntegral h hf - D.predictableIntegral (h.futureSet hA) hx := by
    unfold predictableIntegral
    rw [← map_sub]
    apply congrArg D.integralL2
    apply Subtype.ext
    change hg.toLp g = hf.toLp f - hx.toLp _
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq he)
  rw [eq]
  filter_upwards [Lp.coeFn_sub (D.predictableIntegral h hf)
    (D.predictableIntegral (h.futureSet hA) hx), D.integral_future_event h hf hA] with ω heq hz
  intro hω
  rw [heq,Pi.sub_apply,hz,indicator_of_notMem hω,sub_zero]

private theorem finite_stop_agrees (hτ : IsStoppingTime F τ) (t : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      D.predictableIntegral (h.stopped ((upperStop_isStoppingTime hτ n).min_const t))
        (stopped_memLp ((upperStop_isStoppingTime hτ n).min_const t) hf) ω =
      D.process h hf t ω := by
  induction n with
  | zero =>
    have eq := D.integral_congr (h.stopped ((upperStop_isStoppingTime hτ 0).min_const t))
      (stopped_memLp ((upperStop_isStoppingTime hτ 0).min_const t) hf)
      (h.stopped (isStoppingTime_const F t)) (stopped_memLp (isStoppingTime_const F t) hf)
      (EventuallyEq.of_eq (congrArg (fun ρ => stopped ρ f) (funext fun _ => min_eq_right le_top)))
    rw [eq]
    filter_upwards [D.process_ae h hf t] with ω hω using fun _ => hω.symm
  | succ n ih =>
    let q := denseSeq ℝ≥0 n
    let A := {ω | τ ω ≤ (q : WithTop ℝ≥0) ∧ q < t}
    have hA : MeasurableSet[F q] A := (hτ q).inter (MeasurableSet.const _)
    let h₀ := (upperStop_isStoppingTime hτ n).min_const t
    let h₁ := (upperStop_isStoppingTime hτ (n+1)).min_const t
    have he : stopped (fun ω => min (upperStop τ (n+1) ω) ↑t) f =
        stopped (fun ω => min (upperStop τ n ω) ↑t) f -
        (futureSet q A).indicator (stopped (fun ω => min (upperStop τ n ω) ↑t) f) := by
      funext p
      simp only [Pi.sub_apply,stopped,untilSet,indicator,upperStop,mem_ofPred_eq,
        futureSet,A,le_min_iff,WithTop.coe_le_coe,q]
      by_cases hs : τ p.1 ≤ (denseSeq ℝ≥0 n : WithTop ℝ≥0)
      · simp only [ite_eq_left hs, WithTop.coe_le_coe]
        split_ifs <;> grind
      · simp only [ite_eq_right hs, le_top, and_true]
        split_ifs <;> grind
    filter_upwards [ih, D.step_identity (h.stopped h₀) (stopped_memLp h₀ hf)
      (h.stopped h₁) (stopped_memLp h₁ hf) hA he] with ω hi hs
    intro ht
    exact (hs (fun hp => hp.2.not_ge (WithTop.coe_le_coe.mp (ht.trans hp.1)))).trans (hi ht)

/-- Cutting a marked integrand at any stopping time preserves its process
at deterministic t on {t ≤ τ}, including equality at a jump. -/
theorem process_stopped_agrees (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      D.process (h.stopped hτ) (stopped_memLp hτ hf) t ω = D.process h hf t ω := by
  have ht := D.integral_stop_tendsto h hf (hτ.min_const t)
    (fun n => (upperStop_isStoppingTime hτ n).min_const t)
    (fun n ω => min_le_min (upperStop_ge τ n ω) le_rfl)
    (fun ω => (upperStop_tendsto τ ω).min tendsto_const_nhds)
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [D.process_stopped_ae h hf hτ t, hj,
    ae_all_iff.mpr (fun i => D.finite_stop_agrees h hf hτ t (j i))] with ω he hω hi
  intro hw
  exact he.trans (tendsto_nhds_unique hω
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hi i hw).symm)))

/-- Two globally square-integrable fields agreeing up to τ have matching
integrals at t on the event that τ has not passed. -/
theorem process_congr_until (k : MarkedPredictable F g) (hg : MemLp g 2 (P.prod (intensity a)))
    (hτ : IsStoppingTime F τ)
    (he : stopped τ f =ᵐ[P.prod (intensity a)] stopped τ g) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → D.process h hf t ω = D.process k hg t ω := by
  have eq : D.process (h.stopped hτ) (stopped_memLp hτ hf) =
      D.process (k.stopped hτ) (stopped_memLp hτ hg) := by
    unfold process
    rw [D.integral_congr _ _ _ _ he]
  filter_upwards [D.process_stopped_agrees h hf hτ t, D.process_stopped_agrees k hg hτ t]
    with ω hx hy
  intro ht
  rw [← hx ht, ← hy ht, eq]

end MarkedPRM

/-- A localization certificate need only cover each deterministic horizon
almost surely. Its stops need not be ordered. -/
structure Localization (a : Index) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (f : Ω × Point → ℝ) where
  seq : ℕ → Ω → WithTop ℝ≥0
  stop : ∀ n, IsStoppingTime F (seq n)
  square : ∀ n, MemLp (stopped (seq n) f) 2 (P.prod (intensity a))
  cover : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∃ n, (t : WithTop ℝ≥0) ≤ seq n ω

namespace MarkedPRM
variable (D : MarkedPRM a P F) (h : MarkedPredictable F f)
    (L : Localization a P F f)

def piece (n : ℕ) (t : ℝ≥0) :=
  D.process (h.stopped (L.stop n)) (L.square n) t

theorem piece_martingale (n : ℕ) : Martingale (D.piece h L n) F P :=
  D.process_martingale _ _

theorem piece_compatible {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    (hσf : MemLp (stopped σ f) 2 (P.prod (intensity a))) (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ L.seq n ω → (t : WithTop ℝ≥0) ≤ σ ω →
      D.piece h L n t ω = D.process (h.stopped hσ) hσf t ω := by
  have he : stopped (L.seq n ⊓ σ) (stopped (L.seq n) f) =
      stopped (L.seq n ⊓ σ) (stopped σ f) := by
    rw [stopped_stopped inf_le_left, stopped_stopped inf_le_right]
  filter_upwards [D.process_congr_until (h.stopped (L.stop n)) (L.square n)
    (h.stopped hσ) hσf ((L.stop n).min hσ) (EventuallyEq.of_eq he) t] with ω hω
  exact fun hx hy => hω (le_min hx hy)

private def available (t : ℝ≥0) (ω : Ω) (n : ℕ) : Prop :=
  (t : WithTop ℝ≥0) ≤ L.seq n ω ∨ ¬ ∃ k, (t : WithTop ℝ≥0) ≤ L.seq k ω

omit [IsProbabilityMeasure P] in
private theorem exists_available (t : ℝ≥0) (ω : Ω) : ∃ n, available L t ω n := by
  by_cases hx : ∃ k, (t : WithTop ℝ≥0) ≤ L.seq k ω
  · exact ⟨hx.choose,Or.inl hx.choose_spec⟩
  · exact ⟨0, Or.inr hx⟩

open Classical in
/-- Use the first localization that covers a time. The zero-index piece
is a measurable fallback on the null event of no coverage. -/
def localized (t : ℝ≥0) (ω : Ω) : ℝ :=
  D.piece h L (Nat.find (exists_available L t ω)) t ω

theorem localized_adapted : StronglyAdapted F (D.localized h L) := by
  classical
  intro t
  have hx : MeasurableSet[F t] {ω | ∃ k, (t : WithTop ℝ≥0) ≤ L.seq k ω} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun k => (L.stop k).measurableSet_ge t
  apply Measurable.stronglyMeasurable
  exact Measurable.find (f := fun n => D.piece h L n t) (p := fun n ω => available L t ω n)
    (fun n => ((D.piece_martingale h L n).1 t).measurable)
    (fun n => ((L.stop n).measurableSet_ge t).union hx.compl) (exists_available L t)

open Classical in
theorem localized_agrees (hσ : IsStoppingTime F σ)
    (hσf : MemLp (stopped σ f) 2 (P.prod (intensity a))) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ σ ω →
      D.localized h L t ω = D.process (h.stopped hσ) hσf t ω := by
  filter_upwards [L.cover t, ae_all_iff.mpr fun n => D.piece_compatible h L hσ hσf n t]
    with ω hcover hω
  have ht := Nat.find_spec (exists_available L t ω)
  exact hω _ (Or.resolve_right ht (not_not.mpr hcover))

/-- The selected local process is independent of the localization sequence
at each deterministic time. -/
theorem localized_unique (M : Localization a P F f) (t : ℝ≥0) :
    D.localized h L t =ᵐ[P] D.localized h M t := by
  filter_upwards [L.cover t, ae_all_iff.mpr fun n =>
    D.localized_agrees h L (L.stop n) (L.square n) t, ae_all_iff.mpr fun n =>
    D.localized_agrees h M (L.stop n) (L.square n) t] with ω hc hL hM
  obtain ⟨n,hn⟩ := hc
  exact (hL n hn).trans (hM n hn).symm

theorem localized_of_square (hf : MemLp f 2 (P.prod (intensity a))) (t : ℝ≥0) :
    D.localized h L t =ᵐ[P] D.process h hf t := by
  have hs := isStoppingTime_const F t
  filter_upwards [D.localized_agrees h L hs (stopped_memLp hs hf) t,
    D.process_stopped_agrees h hf hs t] with ω h₁ h₂
  exact (h₁ le_rfl).trans (h₂ le_rfl)

theorem localized_zero : D.localized h L 0 =ᵐ[P] 0 := by
  filter_upwards [D.localized_agrees h L (L.stop 0) (L.square 0) 0,
    D.process_zero (h.stopped (L.stop 0)) (L.square 0)] with ω he hz
  exact (he bot_le).trans hz

end MarkedPRM
end Unified.Stable

#print axioms Unified.Stable.MarkedPRM.process_stopped_agrees
#print axioms Unified.Stable.MarkedPRM.localized_adapted
#print axioms Unified.Stable.MarkedPRM.localized_agrees
#print axioms Unified.Stable.MarkedPRM.localized_unique
#print axioms Unified.Stable.MarkedPRM.localized_of_square
