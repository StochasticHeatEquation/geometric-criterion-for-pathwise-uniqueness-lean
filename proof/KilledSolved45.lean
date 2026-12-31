import KilledBrow45
import KilledPeak45
import KilledMean45

/-! The same finite schedule and the same physical W or N throughout.
The beyond-horizon part of the calendar is used only for regularization. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Tail (peak size)

/-- Internal receipt for a fixed choice of calendar. All data below
are proved from the original tests, order and moment bounds. -/
structure Checked45 (P : Measure Ω) (F : Filtration ℝ≥0 m) (R : Noise45 Ω)
    (G : Set (ℝ≥0 × ℝ)) (r : List Stage) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Law Ω) (X : ℝ≥0 → Law Ω) (A : Calendar45) : Prop where
  schedule : CalendarOf45 A G r T
  equation : Assembled45 P F A R T c u ξ X
  regular : Regular45 P F A R T c u ξ X
  start : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G
  finite : ∀ t ≤ T, ∀ J, R (integrand45 t c u (A.weight t)) J →
    (∫⁻ ω, peak (size J) t ω ∂P) < ∞

variable [F.IsComplete P] [F.IsRightContinuous]

theorem Plan.white_checked45 (hp : Plan G r T) (he : Tests45 P (WhiteRead45 W) r c u X)
    (hx : Measurable[F 0] ξ) (ha : Adapted F X) (h0 : X 0 =ᵐ[P] ξ)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (pu : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    ∃ A, Checked45 P F (WhiteRead45 W) G r T c u ξ X A := by
  obtain ⟨A,hA⟩ := hp.calendar45
  have eq := hp.assemble45 hA (white_local45 W) he hx ha h0 hs
  exact ⟨A,hA,eq,white_regular45 eq pc pu hi ho hr,hs,
    fun t ht _ hj => white_sup45 ht (A.weight_bound t) ho hr hj t⟩

theorem Plan.stable_checked45 (hp : Plan G r T) (he : Tests45 P (stable45 D) r c u X)
    (hx : Measurable[F 0] ξ) (ha : Adapted F X) (h0 : X 0 =ᵐ[P] ξ)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (pu : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    ∃ A, Checked45 P F (stable45 D) G r T c u ξ X A := by
  obtain ⟨A,hA⟩ := hp.calendar45
  have eq := hp.assemble45 hA (stable_local45 D) he hx ha h0 hs
  exact ⟨A,hA,eq,stable_regular45 eq pc pu hi ho hr,hs,
    fun t ht _ hj => stable_sup45 ht (A.weight_bound t) ho hr hj t⟩

omit [F.IsRightContinuous] in
theorem Run.checked45 (g : Run D G r T U c u v ξ X Y)
    (h : Result45 D G r T c u ξ X) (hr : Root45 P a.val T c v) :
    ∃ A, Checked45 P F (stable45 D) G r T c u ξ X A := by
  obtain ⟨A,hA,eq,reg,_⟩ := h
  have hs := g.supported 0 bot_le
  rw [g.starts] at hs
  exact ⟨A,hA,eq,reg,hs,fun t ht _ hj => stable_sup45 ht (A.weight_bound t) g.fields hr hj t⟩

end Unified.DotTakeover.L44
