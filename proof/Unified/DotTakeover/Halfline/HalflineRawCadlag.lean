import Unified.DotTakeover.Halfline.HalflineCanonical
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Takeover.Unsmoothed
open Stable Limit Driven Slice PathSpace
attribute [local instance] measure_borel measure_countable
theorem rawInitial_cont (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    Continuous (fun t : ℝ≥0 => response (rawInitial μ) f t) := by
  let I := rawInitial μ
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f‖ * ‖I.w x‖)
    (Eventually.of_forall fun _ => (signal_int I f _).1)
    (Eventually.of_forall fun _ => ae_of_all _ (signal_bound I f _))
    (I.finite.norm.const_mul _) (ae_of_all _ fun x => ?_)
  have h : Continuous (fun r : ℝ≥0 => Mild.heat f r x * I.w x) :=
    ((Mild.heat_cont f).comp (NNReal.continuous_coe.prodMk continuous_const)).mul continuous_const
  simpa [signal,I,rawInitial] using h.tendsto t

theorem rawInitial_zero (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    response (rawInitial μ) f 0 = ∫ x, f x ∂μ := by simp [response,signal,rawInitial]

variable {ν η : Measure Point} [SFinite ν] [SFinite η] {w : Point → ℝ}
    {u : ℝ → ℝ≥0} {t : ℝ≥0} {μ : FiniteMeasure ℝ}

theorem raw_two_sides (ht : 0 < t) (hm : Measurable u)
    (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hi : Integrable (activeValue w 1 t) ν) (hj : Integrable (activeValue w 1 t) η)
    (hη : ∀ᵐ z ∂η, z.1 ≠ t)
    (he : (fun x => (u x : ℝ)) =ᵐ[volume]
      superpose (rawInitial μ) (source hw hi) (source hw hj) t) :
    ∃ M : FiniteMeasure ℝ, M.toMeasure = Paths.densityMeasure u ∧
      ∀ right : Bool, ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂(if right then post u ν w t else M)) =
        response (rawInitial μ) f t +
          (finiteRead ν w (endTest right t f) - finiteRead η w (endTest right t f)) := by
  let I := rawInitial μ
  let N := source hw hi
  let B := source hw hj
  have hu : Integrable fun x => (u x : ℝ) :=
    (((emission_int I t).integral_prod_left.add
      (emission_int N t).integral_prod_left).sub (emission_int B t).integral_prod_left).congr he.symm
  refine ⟨⟨Paths.densityMeasure u,density_finite hu⟩,rfl,?_⟩
  intro right f
  cases right
  · change (∫ x, f x ∂Paths.densityMeasure u) = _
    rw [Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
    have hs := integral_sub ((density_int I f t).add (density_int N f t)) (density_int B f t)
    simp only [Pi.add_apply] at hs
    rw [MeasureTheory.integral_add (density_int I f t) (density_int N f t)] at hs
    rw [← no_diagonal I f (ae_of_all _ fun _ => ht.ne),← source_left hw hi,
      ← source_left hw hj,← add_sub_assoc,← hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [NNReal.smul_def,smul_eq_mul,hx,superpose,sub_mul,add_mul]
  · exact (raw_combine ht hm hw hp hi hj hη he).2 f

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {δ : Index} {k : ℕ} (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) {a γ : ℝ} (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "v" => rawStage D L μ b hk hg
local notation "X" => rawPath D L μ b hk hg
def rawScalar (right : Bool) (f : ℝ →ᵇ ℝ) (ω : Ω) (t : ℝ≥0) :=
  response (rawInitial μ) f t + pre D L b γ v (endTest right t f) ω
variable [F.IsComplete P]
theorem raw_trace_at :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ M : FiniteMeasure ℝ,
      (0 < t → M.toMeasure = Paths.densityMeasure (v t ω)) ∧
      ∀ right : Bool, ∀ f : ℝ →ᵇ ℝ,
      (∫ x, f x ∂(if right then X t ω else M)) = rawScalar D L μ b hk hg right f ω t := by
  have hv := raw_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi,(boxes D L).1,sparse_history D L] with ω hw hν hs t
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · subst t
    refine ⟨X 0 ω,fun h => (lt_irrefl _ h).elim,fun right f => ?_⟩
    have hz : X 0 ω = μ := ite_eq_left rfl
    rw [hz,rawScalar]
    simp only [NNReal.coe_zero]
    rw [rawInitial_zero]
    cases right <;> simp [pre,finiteNoise,finiteRead,endTest,Slice.cutoff]
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=v) b γ k ω hm
  have hp (z) : 0 ≤ marked b γ k v ω z :=
    mul_nonneg ENNReal.toReal_nonneg (le_max_right ..)
  have hx : (fun x => (v t ω x:ℝ)) =ᵐ[volume]
      superpose (rawInitial μ) (source hmark (hj t).1) (source hmark (hj t).2) t := by
    filter_upwards with x
    rw [superpose,rawInitial_heat,source_heat _ _ le_rfl,source_heat _ _ le_rfl]
    exact pointwise_raw D L μ b hk hg hν (hs t) ht x
  obtain ⟨M,hM,hf⟩ := raw_two_sides ht (field_at hm t) hmark hp
    (hj t).1 (hj t).2 (no_rate_atom L t) hx
  rw [show X t ω = post (v t ω) (Driven.observed D L ω) (marked b γ k v ω) t from ite_eq_right ht.ne']
  exact ⟨M,fun _ => hM,hf⟩

theorem raw_scalar_sides :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ right : Bool, ∀ f : ℝ →ᵇ ℝ,
      Tendsto (rawScalar D L μ b hk hg true f ω) (if right then 𝓝[>] t else 𝓝[<] t)
        (𝓝 (rawScalar D L μ b hk hg right f ω t)) := by
  have hv := raw_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi] with ω hw t right f
  obtain ⟨hN,hj⟩ := hw
  have hm := mark_meas (u:=v) b γ k ω (eval_field hv ω)
  have H (l : Filter ℝ≥0) [l.IsCountablyGenerated] (ht : l ≤ 𝓝 t)
      (hs : ∀ᶠ r in l, if right then t < r else r < t) :
      Tendsto (rawScalar D L μ b hk hg true f ω) l (𝓝 (rawScalar D L μ b hk hg right f ω t)) :=
    ((rawInitial_cont μ f).tendsto t |>.mono_left ht).add
      ((read_side right t ht hs hm (fun r => (hj r).1) f).sub
        (read_side right t ht hs hm (fun r => (hj r).2) f))
  cases right
  · exact H (𝓝[<] t) nhdsWithin_le_nhds self_mem_nhdsWithin
  · exact H (𝓝[>] t) nhdsWithin_le_nhds self_mem_nhdsWithin

theorem raw_cadlag :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) ∧
      ∀ t : ℝ≥0, 0 < t →
        (Function.leftLim (fun r => X r ω) t).toMeasure = Paths.densityMeasure (v t ω) ∧
        (X t ω).toMeasure = Paths.densityMeasure (v t ω) +
          jumpMass (Driven.observed D L ω) (marked b γ k v ω) t := by
  filter_upwards [raw_trace_at D L μ b hk hg,raw_scalar_sides D L μ b hk hg,raw_trace D L μ b hk hg]
    with ω htr hs hi
  choose M hM ht using htr
  have e (r : ℝ≥0) (f : ℝ →ᵇ ℝ) :
      (∫ x, f x ∂X r ω) = rawScalar D L μ b hk hg true f ω r := ht r true f
  have hl (t : ℝ≥0) : Tendsto (fun r => X r ω) (𝓝[<] t) (𝓝 (M t)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [show (∫ x, f x ∂M t) = _ from ht t false f]
    exact (hs t false f).congr fun r => (e r f).symm
  refine ⟨⟨fun t => ?_,fun t => ⟨M t,hl t⟩⟩,fun t hp => ?_⟩
  · apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [e]
    exact (hs t true f).congr fun r => (e r f).symm
  have := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  rw [leftLim_eq_of_tendsto (hl t)]
  exact ⟨hM t hp,(hi t hp).1⟩

#print axioms raw_cadlag
#print axioms raw_trace_at
end SHEClosed.Actual.Takeover.Unsmoothed
