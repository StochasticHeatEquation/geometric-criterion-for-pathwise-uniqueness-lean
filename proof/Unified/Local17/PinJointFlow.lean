/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Flow.lean. -/
import Unified.Local17.PinSHEClosedConditionalRestart
import Unified.Local17.PinSHEClosedConditionalWeakLimit
import Unified.Flow
import Unified.Paths
import Unified.Local17.PinSHEClosedConditionalFiniteEvolution
import Unified.Local17.PinSHEClosedConditionalMarkedClock

open MeasureTheory Set Unified Unified.Absorption
open scoped ENNReal NNReal
noncomputable section
namespace G17Closed.Joint
open G17Closed.Conditional.Finite

/-- Use the simultaneous Picard solution witnessing absorption_flow. -/
def evolution (p : Unified.Absorption.Scheme) : Evolution where
  w := p.flow
  b := cutoff p.A p.n p.ξ p.γ
  cap := p.n ^ p.γ
  pos μ _ ht := (p.mild μ).nonneg _ ht
  integrable μ _ ht := (p.mild μ).integrable ht
  contract μ _ ht := (p.mild μ).mass ht
  ordered _ _ h _ ht := p.ordered h ht
  bounds y r := by
    have h := cutoff_bounds p.A p.radius p.shift.le p.power.1 p.power.2 y r
    refine ⟨h.1, h.2.trans ?_⟩
    by_cases hy : y ∈ Icc (-p.n) p.n
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      exact Real.rpow_nonneg p.radius _
  increasing y _ _ h := sub_nonneg.mp
    (cutoff_increment p.A y p.radius p.shift p.power.1 p.power.2 h).1

def start (μ : State) (d : ℝ) (hd : 0 < d) : State :=
  slice (HeatStart.evolve μ d) (HeatStart.integrable μ hd) (HeatStart.nonneg μ d)

theorem start_mono {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure) {d : ℝ} (hd : 0 < d) :
    (start μ d hd).toMeasure ≤ (start ν d hd).toMeasure :=
  withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (HeatStart.mono μ h hd x))

/-- The same mark list works for all starts. Take d = 1/n. -/
theorem finite_comparison (p : Unified.Absorption.Scheme) (μ ν : State)
    (h : μ.toMeasure ≤ ν.toMeasure) {d : ℝ} (hd : 0 < d) (ms : List Mark) :
    let e := evolution p
    (e.run (start μ d hd) ms).toMeasure ≤ (e.run (start ν d hd) ms).toMeasure ∧
    (∀ t, 0 < t → ∀ y, e.observe (start μ d hd) t y ms ≤ e.observe (start ν d hd) t y ms) ∧
    (e.run (start μ d hd) ms).toMeasure.real univ ≤ μ.toMeasure.real univ +
      (ms.map fun m => m.size * p.n ^ p.γ).sum := by
  refine ⟨(evolution p).run_order (start_mono h hd) ms,
    fun _ ht y => (evolution p).observe_order (start_mono h hd) ht y ms, ?_⟩
  have hb := (evolution p).run_mass (start μ d hd) ms
  unfold start at hb
  rw [slice_mass, HeatStart.mass μ hd] at hb
  exact hb

variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem predictable_measurable (F : Filtration ℝ≥0 m) {w : Paths.Field Ω}
    (hw : Paths.PredictableField F.predictable w) :
    Measurable (fun p : (ℝ≥0 × Ω) × ℝ => w p.1.1 p.1.2 p.2) := by
  have hp : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
    apply MeasurableSpace.generateFrom_le
    rintro _ (⟨A,hA,rfl⟩ | ⟨i,A,hA,rfl⟩)
    · exact (measurableSet_singleton _).prod (F.le _ _ hA)
    · exact measurableSet_Ioi.prod (F.le _ _ hA)
  exact Measurable.mono hw (MeasurableSpace.prod_mono hp le_rfl) le_rfl

theorem marked_measurable (F : ℕ → Filtration ℝ≥0 m) (w : ℕ → Paths.Field Ω)
    (hw : ∀ n, 2 ≤ n → Paths.PredictableField (F n).predictable (w n)) :
    ∀ n, 2 ≤ n → Measurable (Function.uncurry (Conditional.fromPaths w n)) :=
  Conditional.fromPaths_measurable w (fun n hn => predictable_measurable (F n) (hw n hn))


open scoped BoundedContinuousFunction Topology
open Filter

theorem predictable_flow (p : Unified.Absorption.Scheme)
    (F : Filtration ℝ≥0 m) (S : ℕ → Ω → ℝ≥0)
    (hs : ∀ i, IsStoppingTime F (fun ω => S i ω))
    (hzero : ∀ ω, S 0 ω = 0) (hu : ∀ ω t, ∃ i, t < S i ω)
    (Z : ℕ → Ω → State) (hz : ∀ i, Measurable[(hs i).measurableSpace] (Z i))
    (v : Paths.Field Ω) (z : ℝ → ℝ≥0) (hZ : Measurable z)
    (h0 : ∀ ω y, v 0 ω y = z y)
    (hv : ∀ i ω t y, S i ω < t → t ≤ S (i+1) ω →
      v t ω y = (p.flow (Z i ω) ((t : ℝ) - S i ω) y).toNNReal) :
    Paths.PredictableField F.predictable v :=
  Conditional.Restart.restart_predictability S hs hzero hu Z hz
    (fun _ x => (p.flow x.1 x.2.1 x.2.2).toNNReal)
    (fun _ => continuous_real_toNNReal.measurable.comp p.joint) v z hZ h0 hv

theorem left_density {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    (P : Measure Ω) (X : Paths.Process Ω) (v : Paths.Field Ω)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hD : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) = Paths.densityMeasure (v p.2.toNNReal p.1))
    (hm : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun t => X t p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1}) :
    Paths.RepresentsLeft P X v :=
  Conditional.recovered_left_density f sep P X v hX hD hm

omit m in
theorem heat_initial (μ : State) (f : ℝ →ᵇ ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => ∫ y, HeatStart.evolve μ (1 / (k n : ℝ)) y * f y)
      atTop (𝓝 (∫ y, f y ∂μ.toMeasure)) := by
  apply (HeatStart.weak_limit μ f).comp
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop h,
    (h.eventually (eventually_gt_atTop 0)).mono fun n hn => one_div_pos.mpr hn⟩

end G17Closed.Joint
