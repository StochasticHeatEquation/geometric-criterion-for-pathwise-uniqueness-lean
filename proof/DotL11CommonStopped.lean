import DotL11CommonDrift
import DotL11CommonDynamic

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- A single joint sequence for the dynamic formulas and the noise limit.
The inclusive min retains a jump located at the physical cut. -/
def stoppedSequence (a : Paths.Field Ω) (T : ℝ≥0) (n : ℕ)
    (U : ℕ → ℝ≥0 → Ω → ℝ) (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  U j (min t (cut a T n ω)) ω

variable {U J : ℕ → ℝ≥0 → Ω → ℝ}

theorem stopped_identity (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C)
    (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j)) (n : ℕ) :
    SmoothIdentity P T δ μ X a n f q (stoppedSequence a T n U) := by
  intro j s hs
  obtain ⟨ψ,L,hr,hg⟩ := h.regular j
  let τ := fun ω => min (clock ((T:ℝ)+δ) s) (cut a T n ω)
  have hτ : ∀ ω, τ ω ≤ T := fun ω => (min_le_right ..).trans (cut_le a T n ω)
  filter_upwards [dynamic_at sol op hr (hU j) τ hτ,
    physical_drift sol h.toProfiles j hr hg] with ω hd he
  have he' := he n s hs
  unfold τ at hd
  rw [he'] at hd
  rw [sub_zero] at hd
  exact hd.trans (by unfold pair obs stoppedSequence; ring)

theorem stopped_identification (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C)
    (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j)) {n : ℕ}
    (hc : ∀ j, ∀ t ≤ T, (stoppedSequence a T n U j t) =ᵐ[P] (J j t)) :
    SmoothIdentity P T δ μ X a n f q J := by
  intro j s hs
  have ht : clock ((T:ℝ)+δ) s ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hs.1])
  filter_upwards [stopped_identity sol h op hU n j s hs,hc j _ ht] with ω hw he
  exact hw.trans (by rw [he])

/-- The deterministic readings plus convergence of that very same stopped
sequence imply the full R10 approximation. No stopped weak formula is assumed. -/
theorem approximation_of_readings (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C)
    (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j))
    (hl : ∀ n, NoiseLimit P T δ (stoppedSequence a T n U) (actualNoise ok sol hk he hd R T n)) :
    Approximation ok sol hk he hd R T f q :=
  fun n => ⟨_,stopped_identity sol h op hU n,hl n⟩

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
