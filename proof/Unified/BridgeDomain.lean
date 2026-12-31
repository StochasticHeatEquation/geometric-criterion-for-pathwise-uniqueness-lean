import Unified.BridgeSolution
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

variable {D : MarkedPRM a P F} {I J : ℝ≥0 → Ω → ℝ}
    {f : Ω × Point → ℝ}

theorem MarkedPRM.value_congr (D : MarkedPRM a P F) (h : SimpleWindow a F g)
    (k : SimpleWindow a F f) (he : g =ᵐ[P.prod (intensity a)] f) :
    ∀ᵐ ω ∂P, ∀ t, D.value g t ω = D.value f t ω := by
  apply cadlag_indistinguishable (D.value_cadlag h) (D.value_cadlag k)
  intro t
  refine (D.value_ae h t).trans (EventuallyEq.trans ?_ (D.value_ae k t).symm)
  unfold process
  rw [D.integral_congr h.pred h.square k.pred k.square he]

theorem IsIntegral.congr_field (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (h : MarkedPredictable F g) (k : MarkedPredictable F f)
    (he : g =ᵐ[P.prod (intensity a)] f) :
    IsIntegral D (fun ω p => f (ω,p)) I := by
  apply (D.canonical_iff f I).mp
  intro T ε hε
  apply ((D.canonical_iff g I).mpr hi T ε hε).congr'
  filter_upwards with n
  have hv := D.value_congr ((canonical h a).finite n) ((canonical k a).finite n) (by
    filter_upwards [he] with z hz
    by_cases hs : z.2 ∈ (exhaustion a n).carrier <;> simp [trunc,hs,hz])
  apply measure_congr
  filter_upwards [hv] with ω hw
  simp only [hw]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem Compensated.congr_field (hi : Compensated D g I)
    (k : MarkedPredictable F f) (he : g =ᵐ[P.prod (intensity a)] f) :
    Compensated D f I := by
  apply (hi.isIntegral.congr_field hi.predictable k he).compensated k
  intro T
  filter_upwards [hi.localCost T,Measure.ae_ae_of_ae_prod he] with ω hw hω
  have hh : spent a g ω T = spent a f ω T := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hω] with p hp
    exact congrArg cost hp
  exact hh ▸ hw

/-- Full local domain for a real-valued predictable amplitude times a positive mark. -/
theorem MarkedPRM.amplitude_iff (D : MarkedPRM a P F) (H : Ω → ℝ≥0 → ℝ → ℝ)
    (h : MarkedPredictable F (fun p => H p.1 p.2.1 p.2.2.1 * max p.2.2.2 0)) :
    (∃ I, Compensated D (fun p => H p.1 p.2.1 p.2.2.1 * max p.2.2.2 0) I ∧
      Adapted F I ∧ Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun t => I t ω)) ↔
      ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ s in Ioc 0 T, ∫⁻ y, ‖H ω s y‖ₑ ^ a.val
        ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal)) < ∞ := by
  rw [D.exists_compensated_iff h]
  exact localCost_iff_amplitude (H := H) a (fun ω =>
    h.measurable.comp (measurable_const.prodMk measurable_id))


omit [F.IsRightContinuous] in
/-- A signed unmarked predictable amplitude requires no extra mark regularity. -/
theorem predictable_lift {H : Ω → ℝ≥0 → ℝ → ℝ}
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) :
    MarkedPredictable F (fun p => H p.1 p.2.1 p.2.2.1 * max p.2.2.2 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) :=
    measurable_fst.comp measurable_snd
  exact (h.comp (measurable_fst.prodMk hx)).mul
    ((measurable_snd.comp measurable_snd).max measurable_const)

universe w

/-- A comparison of two formulations of the criterion's left-hand property.
The two processes share the driver, filtration, and deterministic start. -/
def SameNoise (a : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) (localForm : Bool) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (N : MarkedPRM a Q G)
    {X Y : Paths.Process S} {u v : Paths.Field S},
    (if localForm then LocalSolution N γ μ X u else Solution N γ μ X u) →
    (if localForm then LocalSolution N γ μ Y v else Solution N γ μ Y v) →
    ∀ᵐ ω ∂Q, ∀ t, X t ω = Y t ω

theorem sameNoise_iff (a : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) :
    SameNoise.{w} a γ μ true ↔ SameNoise.{w} a γ μ false := by
  simp only [SameNoise,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · intro h S mS Q inst G hr hc N X Y u v hx hy
    exact h N hx.toLocal hy.toLocal
  · intro h S mS Q inst G hr hc N X Y u v hx hy
    exact h N hx.toSolution hy.toSolution

end Unified.Stable
