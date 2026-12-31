import DotL11CommonOperator
import DotL11PhysicalReading

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 450000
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

variable {U : ℕ → ℝ≥0 → Ω → ℝ}

/-- At each deterministic time, convergence of the operator and convergence
of the very same residual identify the limiting noise with the given driver. -/
theorem fixed_residual (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j))
    (hI : Reading P G T (reverseTest T δ (V K e R)) I) (ht : t ≤ T) :
    residual T δ μ X a (V K e R) (heat K e R) t =ᵐ[P] I t := by
  obtain ⟨k,hk',hw⟩ := (operator_limit h.toProfiles hk he hd op ht).exists_seq_tendsto_ae
  filter_upwards [hw,density_integrable sol T,hI.fixed t ht,
      ae_all_iff.mpr (fun j => (hU j).fixed t ht),
      ae_all_iff.mpr (smooth_residual sol h op hU)] with ω hy hi ha hb hc
  refine Eq.trans ?_ ha
  refine tendsto_nhds_unique_of_eventuallyEq
    ((residual_limit (μ:=μ) (X:=X) h.toProfiles ht hi).comp hk'.tendsto_atTop) hy ?_
  exact Eventually.of_forall (fun j => ((hb (k j)).trans (hc (k j) t ht)).symm)

/-- The countable intersection uses right continuity of the original V,
not continuity of the driving noise. It includes both ends of the strip. -/
theorem all_residual (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j))
    (hI : Reading P G T (reverseTest T δ (V K e R)) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, residual T δ μ X a (V K e R) (heat K e R) t ω = I t ω := by
  refine all_times ?_ hI.right (fun t ht => fixed_residual sol h hk he hd op hU hI ht)
  filter_upwards [(scheme_data sol).cadlag,density_integrable sol T] with ω hy hi t ht
  exact ((V_right (R:=R) hk he hd hy ht).sub continuousWithinAt_const).add
    (rate_right (h.toProfiles.forward (le_refl T) hi).2.1 ht)

/-- Pathwise simultaneous convergence is preserved by all random time
evaluations valued in the original compact time interval. -/
theorem readings_converge (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j))
    (hI : Reading P G T (reverseTest T δ (V K e R)) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun j => U j t ω) atTop (𝓝 (I t ω)) := by
  filter_upwards [ae_all_iff.mpr (smooth_residual sol h op hU),density_integrable sol T,
    all_residual sol h hk he hd op hU hI] with ω hw hi hi' t ht
  rw [←hi' t ht]
  exact (residual_limit h.toProfiles ht hi).congr' (Eventually.of_forall
    (fun j => (hw j t ht).symm))

def ReadsCut (P : Measure Ω) (a : Paths.Field Ω) (T : ℝ≥0)
    (I : ℝ≥0 → Ω → ℝ) (M : ℕ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ n, ∀ t ≤ T, (fun ω => I (min t (cut a T n ω)) ω) =ᵐ[P] M n t

theorem stopped_noise_limit (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C)
    (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j))
    (hI : Reading P G T (reverseTest T δ (V K e R)) I)
    (hc : ReadsCut P a T I (actualNoise ok sol hk he hd R T)) (n : ℕ) :
    NoiseLimit P T δ (stoppedSequence a T n U) (actualNoise ok sol hk he hd R T n) := by
  intro s hs
  let z := clock ((T:ℝ)+δ) s
  have hz : z ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hs.1])
  refine tendstoInMeasure_of_tendsto_ae (fun j => stopped_meas sol h op hU n j z) ?_
  filter_upwards [readings_converge sol h hk he hd op hU hI,hc n z hz] with ω hw hv
  exact (show Tendsto (fun j => stoppedSequence a T n U j z ω) atTop
    (𝓝 (actualNoise ok sol hk he hd R T n z ω)) by
      rw [← hv]
      exact hw _ ((min_le_left z _).trans hz))

theorem approximation_of_cut (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C)
    (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j))
    (hI : Reading P G T (reverseTest T δ (V K e R)) I)
    (hc : ReadsCut P a T I (actualNoise ok sol hk he hd R T)) :
    Approximation ok sol hk he hd R T f q :=
  approximation_of_readings ok sol hk he hd h op hU
    (stopped_noise_limit ok sol hk he hd h op hU hI hc)

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
