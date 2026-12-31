import KilledAt45
import Unified.Theory07.SurvivalMean
import Unified.Theory07.SwitchBoundary

/-! The half-open intervals in the boundary loss calculation. The
old and new sections may both be imposed at deterministic cuts since a
positive-time Brownian marginal has no atom at their endpoints. -/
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

def dyadic45 (n : ℕ) (K q : ℝ) : Set (ℝ≥0 × ℝ) :=
  {p | ∀ i ∈ Finset.Icc 1 n, Killing.v n i ≤ (p.1:ℝ) →
    (p.1:ℝ) ≤ Killing.v n (i-1) → |p.2| < radius K q i}

theorem dyadic_event45 (n : ℕ) (K q : ℝ) (t : ℝ≥0) (x : ℝ) :
    {w : Traj | ∀ s ≤ t, (s,x+w s) ∈ dyadic45 n K q} =ᵐ[Wiener]
      (failure (fun _ => x) Killing.coord n t K q)ᶜ := by
  filter_upwards [clear_ae Wiener_brownian n K q x,
    pathOf_ae Wiener_brownian] with w hclear hw
  change (∀ s ≤ t, (s,x+w s) ∈ dyadic45 n K q) ↔
    w ∉ failure (fun _ => x) Killing.coord n t K q
  rw [stay_iff]
  constructor
  · intro h i hi s hs
    have e := stage_subset_closed n i t hs
    exact h s (NNReal.coe_le_coe.mp e.2.1) i hi e.1 e.2.2
  intro h s hs i hi hlo hhi
  have he := switch_upgrade (u := t) hclear (by
    intro j hj a ha
    rw [hw]
    exact h j hj a ha) i hi s ⟨hlo,NNReal.coe_le_coe.mpr hs,hhi⟩
  rw [hw] at he
  exact he

omit [IsProbabilityMeasure P] in
theorem Checked45.dyadic (g : Checked45 P F R (dyadic45 n K q) r T c u ξ X A)
    (ht : t ≤ T) :
    P[regular45 X T t | F 0] =ᵐ[P] (fun ω =>
      ∫ x, Killing.survival Killing.coord Wiener n t K q x ∂(ξ ω).toMeasure) := by
  refine (g.survival ht).trans (ae_of_all _ fun ω => ?_)
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg ENNReal.toReal (measure_congr (dyadic_event45 n K q t x)))

end Unified.DotTakeover.L44
