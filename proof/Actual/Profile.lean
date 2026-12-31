import Actual.StableMean

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {M : ℝ≥0 → Ω → ℝ} {T s : ℝ≥0} {x : ℝ}

theorem back_measurable (ha : Adapted F X) (hs : s < T) :
    Measurable[(borel ℝ).prod (F T)] (fun p : ℝ × Ω => back X T p.1 s p.2) := by
  let : MeasurableSpace Ω := F T
  have hp : 0 < (T:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
  apply measurable_uncurry_of_continuous_of_measurable (u:=fun x => back X T x s)
  · intro ω
    rw [continuous_iff_continuousAt]
    intro x
    exact (HeatStart.joint_continuous (X s ω) hp x).comp (f:=fun y => ((T:ℝ)-s,y))
      (continuous_const.prodMk continuous_id).continuousAt
  intro x
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => heatKernel (T-s) (x-y),(continuous_heatKernel hp).comp
      (continuous_const.sub continuous_id)⟩ (heatKernel (T-s) 0) (by
        intro y z
        rw [Real.dist_eq,abs_le]
        dsimp
        constructor <;> linarith [heatKernel_nonneg (T-s) (x-y),heatKernel_nonneg (T-s) (x-z),
          heatKernel_le_at_zero hp (x-y),heatKernel_le_at_zero hp (x-z)])
  exact (pairing_measurable f).comp ((ha s).mono (F.mono hs.le) le_rfl)

/-- A common version for all moment exponents. Taking the positive part
after the scalar liminf makes exceptional sample values harmless. -/
def profile (X : Paths.Process Ω) (ht : 0 < T) (x : ℝ) (ω : Ω) : ℝ≥0 :=
  (liminf (fun n => back X T x ((approach ht).choose n) ω) atTop).toNNReal

theorem profile_measurable (ha : Adapted F X) (ht : 0 < T) :
    Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht)) :=
  measurable_real_toNNReal.comp (Measurable.liminf (fun n =>
    back_measurable ha ((approach ht).choose_spec.1 n)))

theorem Trace.profile_ae (h : Trace P F μ X T x M) (ht : 0 < T) :
    (fun ω => (profile X ht x ω : ℝ)) =ᵐ[P] endpoint μ T x M := by
  obtain ⟨hs,hl⟩ := (approach ht).choose_spec
  filter_upwards [h.positive ht,h.left,ae_all_iff.mpr (fun n => h.heat _ (hs n))] with ω hp hw he
  have ht' : Tendsto (fun n => back X T x ((approach ht).choose n) ω) atTop
      (𝓝 (endpoint μ T x M ω)) := ((hw.comp hl).const_add (HeatStart.evolve μ T x)).congr
        fun n => (he n).symm
  rw [profile,ht'.liminf_eq,Real.coe_toNNReal _ hp]

theorem Trace.integrable (h : Trace P F μ X T x M) {s : ℝ≥0} (hs : s ≤ T) :
    Integrable (M s) P := by
  refine ⟨h.adapted.measurable.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.peak.lt_top
  filter_upwards [h.zero] with ω hz
  refine le_iSup₂_of_le (s:ℝ) ⟨s.val_nonneg,hs⟩ ?_
  simp [hz]

structure TerminalResult (P : Measure Ω) (X : Paths.Process Ω) (μ : FiniteMeasure ℝ)
    (ht : 0 < T) (x : ℝ) (k γ : ℝ) (qs : Set ℝ) (C : ℝ → ℝ) : Prop where
  integrable : Integrable (fun ω => (profile X ht x ω : ℝ)) P
  mean : (∫ ω, (profile X ht x ω : ℝ) ∂P) = HeatStart.evolve μ T x
  before : ∀ s < T, Integrable (back X T x s) P
  L1 : Tendsto (fun s => ∫⁻ ω, ‖back X T x s ω - (profile X ht x ω : ℝ)‖ₑ ∂P) (𝓝[<] T) (𝓝 0)
  moment : ∀ q ∈ qs,
    eLpNorm (fun ω => (profile X ht x ω : ℝ) - HeatStart.evolve μ T x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (C q * ((T:ℝ)^k + (T:ℝ)^(k*(1-γ))*HeatStart.evolve μ T x^γ))

variable [IsProbabilityMeasure P]

theorem Trace.result {u : Paths.Field Ω} {a γ k : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}
    (h : Trace P F μ X T x M) (ht : 0 < T) (path : Paths.WeakData P F a μ X u)
    (hm : (∫ ω, M T ω ∂P) = 0)
    (hb : ∀ q ∈ qs, ∀ s, ∃ J, Operator P X s J ∧ SmoothedBound P μ J s k γ q (C q)) :
    TerminalResult P X μ ht x k γ qs C := by
  have hi (s) (hs : s ≤ T) := (integrable_const (μ:=P) (HeatStart.evolve μ T x)).add
    (h.integrable hs)
  refine ⟨(hi T le_rfl).congr (h.profile_ae ht).symm,?_,
    fun s hs => (hi s hs.le).congr (h.heat s hs).symm,?_,?_⟩
  · rw [integral_congr_ae (h.profile_ae ht),endpoint_fun,integral_add (integrable_const _)
      (h.integrable le_rfl),hm]
    simp
  · refine h.L1.congr fun s => lintegral_congr_ae ?_
    filter_upwards [h.profile_ae ht] with ω hw using by rw [hw]
  · intro q hq
    rw [eLpNorm_congr_ae (show (fun ω => (profile X ht x ω : ℝ) - HeatStart.evolve μ T x) =ᵐ[P]
      fun ω => endpoint μ T x M ω - HeatStart.evolve μ T x from
      (h.profile_ae ht).sub (EventuallyEq.rfl))]
    exact h.bound ht path (hb q hq)
  where endpoint_fun : endpoint μ T x M = fun ω => HeatStart.evolve μ T x + M T ω := rfl

end SHEClosed.Actual
