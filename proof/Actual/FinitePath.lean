import Actual.TwoSides
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] measure_borel measure_countable
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "vₖ" => stage D L μ b hk hg

def finitePath : Paths.Process Ω := fun t ω =>
  if t = 0 then spread μ (by positivity : 0 < 1/(k:ℝ))
  else observation D L μ b hk hg t ω

theorem at_zero (ω : Ω) : finitePath D L μ b hk hg 0 ω =
    spread μ (by positivity : 0 < 1/(k:ℝ)) := ite_eq_left rfl

theorem at_positive (ht : 0 < t) :
    finitePath D L μ b hk hg t = observation D L μ b hk hg t :=
  funext fun _ => ite_eq_right ht.ne'

def scalar (right : Bool) (f : ℝ →ᵇ ℝ) (ω : Ω) (t : ℝ≥0) :=
  response (initial μ hk) f t + pre D L b γ vₖ (endTest right t f) ω

variable [F.IsComplete P]
local notation "Xₖ" => finitePath D L μ b hk hg

theorem trace_at :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ M : FiniteMeasure ℝ,
      (0 < t → M.toMeasure = Paths.densityMeasure (vₖ t ω)) ∧
      ∀ right : Bool, ∀ f : ℝ →ᵇ ℝ,
      (∫ x, f x ∂(if right then Xₖ t ω else M)) = scalar D L μ b hk hg right f ω t := by
  have hv := stage_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi,(boxes D L).1,sparse_history D L] with ω hw hν hs t
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht|ht
  · subst t
    refine ⟨Xₖ 0 ω,fun h => (lt_irrefl _ h).elim,fun right f => ?_⟩
    rw [scalar,initial_test]
    simp [at_zero,spread_test,pre,finiteNoise,finiteRead,endTest,cutoff]
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=vₖ) b γ k ω hm
  have hp (z) : 0 ≤ marked b γ k vₖ ω z :=
    mul_nonneg ENNReal.toReal_nonneg (le_max_right ..)
  have hx : (fun x => (vₖ t ω x:ℝ)) =ᵐ[volume]
      superpose (initial μ hk) (source hmark (hj t).1) (source hmark (hj t).2) t := by
    filter_upwards with x
    rw [superpose,initial_heat _ _ (NNReal.coe_pos.mpr ht),
      source_heat _ _ le_rfl,source_heat _ _ le_rfl]
    exact pointwise_stage D L μ b hk hg hν (hs t) ht x
  obtain ⟨M,hM,hf⟩ := two_sides hk ht (field_at hm t) hmark hp
    (hj t).1 (hj t).2 (no_rate_atom L t) hx
  rw [at_positive D L μ b hk hg ht]
  exact ⟨M,fun _ => hM,hf⟩

theorem scalar_sides :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ right : Bool, ∀ f : ℝ →ᵇ ℝ,
      Tendsto (scalar D L μ b hk hg true f ω) (if right then 𝓝[>] t else 𝓝[<] t)
        (𝓝 (scalar D L μ b hk hg right f ω t)) := by
  have hv := stage_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi] with ω hw t right f
  obtain ⟨hN,hj⟩ := hw
  have hm := mark_meas (u:=vₖ) b γ k ω (eval_field hv ω)
  have H (l : Filter ℝ≥0) [l.IsCountablyGenerated] (ht : l ≤ 𝓝 t)
      (hs : ∀ᶠ r in l, if right then t < r else r < t) :
      Tendsto (scalar D L μ b hk hg true f ω) l (𝓝 (scalar D L μ b hk hg right f ω t)) :=
    ((initial_cont μ hk f).tendsto t |>.mono_left ht).add
      ((read_side right t ht hs hm (fun r => (hj r).1) f).sub
        (read_side right t ht hs hm (fun r => (hj r).2) f))
  cases right
  · exact H (𝓝[<] t) nhdsWithin_le_nhds self_mem_nhdsWithin
  exact H (𝓝[>] t) nhdsWithin_le_nhds self_mem_nhdsWithin

end SHEClosed.Actual.Slice
