import KilledChain45
import SHEUnified.R2.ZeroComparison

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener)
open Unified.Stable (Index MarkedPRM Compensated)
open Unified.Gaussian (pair)
open Unified.Resolve
open RegularizedBounds (mass)
open SHEUnified.R2
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {T t s : ℝ≥0} {V : Window} {U : Set ℝ} {I : ℝ × ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ}
    {X Z : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

theorem fixed_flat45 (V : Window) (T : ℝ≥0) :
    (Calendar45.fixed V).Flat 0 T V := ⟨fun _ h => h,fun _ _ _ => Iff.rfl⟩

theorem Slab45.initial_ae (g : Slab45 D V T U c u ξ X)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ V.V) : X 0 =ᵐ[P] ξ := by
  apply probe_agreement
  intro j
  obtain ⟨I,hI,eI⟩ := g.formula 0 bot_le (probe j) (probe j).continuous.measurable _
    (probe j).norm_coe_le_norm
  obtain ⟨J,hJ,eJ⟩ := zero_prefix45 D V U c u hx (probe j)
  filter_upwards [eI,eJ,hI.unique hJ] with ω h1 h2 e
  rw [h1,h2,e 0]

theorem Slab45.assemble (g : Slab45 D V T U c u ξ X)
    (hc : ∀ s ω y, y ∉ U → c s ω y = 0) (h0 : X 0 =ᵐ[P] ξ) :
    Assembled45 P F (Calendar45.fixed V) (stable45 D) T c u ξ X :=
  ⟨g.known,g.adapted,h0,fun _ h => g.support h,
    .next .start bot_le (fixed_flat45 V T) (g.restart.step hc le_rfl 0)⟩

theorem stable_empty45 (hξ : Measurable[F 0] ξ)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ (openInterval I).V)
    (hy : StableEvolution D (some I) T c u ξ .empty X)
    (pc : PredictableField F c)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    Assembled45 P F (Calendar45.fixed (openInterval I)) (stable45 D) T c u ξ X ∧
    Conclusion45 P F (Calendar45.fixed (openInterval I)) (stable45 D) T c u ξ X := by
  have g := original_slab45 hξ hy
  have h := g.assemble (fun _ _ _ hn => (hn trivial).elim) (g.initial_ae hx)
  exact ⟨h,stable_killed45 h pc hy.2.1.1 hi ho hr⟩

/-- The zero-density presentation returned by the paired cap-removal
construction. Both states, their original multiplier and their fields
stay unchanged. No additional moment of the right state is used. -/
theorem stable_density45 (hξ : Measurable[F 0] ξ)
    (hzero : Density F P T 0)
    (hy : StableEvolution D (some I) T c u ξ
      (originalSources (.density .empty 0 hzero)) X)
    (h0 : X 0 =ᵐ[P] ξ) (pc : PredictableField F c)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : ∀ s ≤ T, Ordered P T (X s) (Z s) u v) (hr : Root45 P a.val T c v) :
    Assembled45 P F (Calendar45.fixed (openInterval I)) (stable45 D) T c u ξ X ∧
    Conclusion45 P F (Calendar45.fixed (openInterval I)) (stable45 D) T c u ξ X := by
  have g : Slab45 D (openInterval I) T univ c u ξ X := by
    refine ⟨hξ,hy.1,?_⟩
    intro t ht φ hφ B hb
    obtain ⟨J,hJ,he⟩ := (hy.2.2.2.2.1 t ht).1 φ hφ B hb
    refine ⟨J,hJ,?_⟩
    simpa [givenStart,givenValue,originalSources,stableTest,sourceRead] using he
  have h := g.assemble (fun _ _ _ hn => (hn trivial).elim) h0
  exact ⟨h,stable_killed45 h pc hy.2.1.1 hi ((ho 0 bot_le).mono fun _ hx => hx.2) hr⟩

/-- Prefix equations on the original white noise suffice. The kernel is
unprojected and the initial law need only be known at the start. -/
theorem white_fixed45 (hξ : Measurable[F 0] ξ)
    (ha : Adapted F X) (h0 : X 0 =ᵐ[P] ξ)
    (he : ∀ s ≤ T, ∀ φ : ℝ → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      ∃ J, WhiteRead45 W (integrand45 s c u (V.test Wiener s φ)) J ∧
        ∀ᵐ ω ∂P, evaluate (X s) φ ω = startRead ξ (V.test Wiener s φ) ω + J s ω)
    (pc : PredictableField F c) (pu : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    Assembled45 P F (Calendar45.fixed V) (WhiteRead45 W) T c u ξ X ∧
    Conclusion45 P F (Calendar45.fixed V) (WhiteRead45 W) T c u ξ X := by
  have hs (s : ℝ≥0) (hs : s ≤ T) :
      ∀ᵐ ω ∂P, ∀ᵐ x ∂(X s ω).toMeasure, x ∈ V.V := by
    let A := V.Vᶜ
    have hA := V.opened.measurableSet.compl
    obtain ⟨J,hj,e⟩ := he s hs (oneSet A)
      (measurable_const.indicator hA) (by
        intro x
        simp only [oneSet,indicator,Pi.one_apply]
        split <;> simp)
    have ho' : V.test Wiener s (oneSet A) = 0 := V.outside_test Wiener s
    have hz : integrand45 s c u (V.test Wiener s (oneSet A)) = 0 := by
      funext r ω x
      simp [integrand45,ho']
    rw [hz] at hj
    have hzero := white_local45 W (le_refl s) hj hj (by intro r ω x; simp)
    filter_upwards [e,hzero] with ω hw h0'
    rw [ho',h0',sub_self] at hw
    simp only [evaluate,pair,oneSet,A,integral_indicator_one hA,Measure.real,
      startRead,massRead,Pi.zero_apply,integral_zero,add_zero] at hw
    exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hw |>.resolve_right (measure_ne_top _ _))
  have g : Assembled45 P F (Calendar45.fixed V) (WhiteRead45 W) T c u ξ X := by
    refine ⟨hξ,ha,h0,hs,.next .start bot_le (fixed_flat45 V T) ?_⟩
    intro s h φ hφ hb
    obtain ⟨J,hJ,eq⟩ := he s h.2 φ hφ hb
    refine ⟨J,hJ,?_⟩
    filter_upwards [eq,h0] with ω hw hω
    rw [hw,hω]
    rfl
  exact ⟨g,white_killed45 g pc pu hi ho hr⟩

end Unified.Theory10.Window
