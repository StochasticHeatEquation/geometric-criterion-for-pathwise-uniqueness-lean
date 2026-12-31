import KilledDyadic45

/-! The exact normalization in the dyadic survival calculation and
the fourth-moment estimate when that application supplies its own
initial law. The linear comparison theorem needs neither hypothesis. -/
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

open Unified.Theory07 Unified.Theory07.Killing
variable {n : ℕ} {K q : ℝ}

theorem dyadic_half45 (n : ℕ) (K q : ℝ) (t : ℝ≥0) (x : ℝ) :
    {w : Traj | ∀ s ≤ t, (s,x+w s) ∈ dyadic45 n K q} =ᵐ[Wiener]
      (halfFailure (fun _ => x) Killing.coord n t K q)ᶜ :=
  (dyadic_event45 n K q t x).trans (terminal_ae Wiener_brownian n t K q x).symm

theorem dyadic_zero45 (t : ℝ≥0) {x : ℝ} (hx : ((0:ℝ≥0),x) ∉ dyadic45 n K q) :
    Killing.survival Killing.coord Wiener n t K q x = 0 := by
  have he : {w : Traj | ∀ s ≤ t, (s,x+w s) ∈ dyadic45 n K q} =ᵐ[Wiener] ∅ := by
    filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    change w 0 = 0 at hw
    exact iff_of_false (fun h => hx (by simpa [hw] using h 0 bot_le)) (notMem_empty _)
  unfold Killing.survival Measure.real
  rw [measure_congr ((dyadic_event45 n K q t x).symm.trans he),measure_empty,
    ENNReal.toReal_zero]

omit [IsProbabilityMeasure P] in
theorem Checked45.normalized (g : Checked45 P F R (dyadic45 n K q) r T c u ξ X A)
    (ht : t ≤ T) {b : Ω → ℝ≥0} {π : Ω → Measure ℝ}
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure =
      (b ω : ℝ≥0∞) • (π ω).restrict {x | ((0:ℝ≥0),x) ∈ dyadic45 n K q}) :
    P[regular45 X T t | F 0] =ᵐ[P] fun ω =>
      (b ω : ℝ) * ∫ x, Killing.survival Killing.coord Wiener n t K q x ∂(π ω) := by
  refine (g.dyadic ht).trans ?_
  filter_upwards [hi] with ω hw
  rw [hw,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => dyadic_zero45 t hx)]

omit [IsProbabilityMeasure P] in
theorem Checked45.boundary (g : Checked45 P F R (dyadic45 n K q) r T c u ξ X A)
    (ht : t ≤ T) {b : Ω → ℝ≥0} {π : Ω → Measure ℝ}
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure =
      (b ω : ℝ≥0∞) • (π ω).restrict {x | ((0:ℝ≥0),x) ∈ dyadic45 n K q})
    {C : ℝ} (hp : ∀ᵐ ω ∂P, IsProbabilityMeasure (π ω) ∧
      Integrable (fun x => x^4) (π ω) ∧ (∫ x, x^4 ∂(π ω)) ≤ C * Killing.s n ^ 2)
    (hK : 0 < K) (hq : 2 < q) :
    ∀ᵐ ω ∂P, (b ω : ℝ) - (P[regular45 X T t | F 0]) ω ≤
      (b ω : ℝ) * lossBound n K q C := by
  filter_upwards [g.normalized ht hi,hp] with ω he hw
  let : IsProbabilityMeasure (π ω) := hw.1
  rw [he]
  exact deficit_bound Wiener_brownian hw.2.1 hw.2.2 hK hq t (b ω).coe_nonneg

end Unified.DotTakeover.L44
