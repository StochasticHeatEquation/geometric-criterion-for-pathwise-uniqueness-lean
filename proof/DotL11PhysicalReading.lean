import DotL11PhysicalDct
import DotL11ReadingMeas

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 480000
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

def residual (T : ℝ≥0) (δ : ℝ) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω) (p Q : Shape) (t : ℝ≥0) (ω : Ω) :=
  pair (X t ω) (p ((T:ℝ)+δ-t)) - pair μ (p ((T:ℝ)+δ)) +
    (∫ v in Ioc (0:ℝ) t, spaceRate Q ((T:ℝ)+δ) a ω v)

/-- Every smooth noise reading is the same path functional at all times.
Only the original weak density is used, at product-a.e. interior points. -/
theorem smooth_residual (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C) (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j)) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, U j t ω = residual T δ μ X a (f j) (q j) t ω := by
  obtain ⟨ψ,L,hr,hg⟩ := h.regular j
  filter_upwards [dynamic_all sol op hr (hU j),
    Mild.weak_pair_root (scheme_data sol) T] with ω hd hw t ht
  have hq : (∫ v in Ioc (0:ℝ) t, Mild.rate (fun z => X z ω) (reverseTest T δ (f j)) ψ v)
      = -(∫ v in Ioc (0:ℝ) t, spaceRate (q j) ((T:ℝ)+δ) a ω v) := by
    rw [← integral_neg]
    have hu' : Ioc (0:ℝ) t ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu' hw,ae_restrict_mem measurableSet_Ioc]
      with v hv hv'
    unfold reverseTest
    rw [rate_eq_neg (Q:=q j) (δ:=δ) hr hg (Ioc_subset_Icc_self (hu' hv')),hv]
    unfold spaceRate
    simp only [mul_comm]
  have E := hd t ht
  unfold reverseTest at hq
  rw [hq,sub_zero] at E
  unfold residual
  rw [E]
  ring

theorem smooth_meas (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C) (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j)) (j : ℕ) (ht : t ≤ T) :
    AEMeasurable (U j t) P := by
  obtain ⟨ψ,L,hr,_⟩ := h.regular j
  have hdata := scheme_data sol
  have hm := FiniteMeasure.continuous_integral_of_continuous_of_norm_le L
    (hr.test _ (Mild.time_mem ht)).1.continuous (fun x => (hr.bound _ (Mild.time_mem ht) x).1)
  have ho := hm.measurable.comp ((hdata.adapted t).mono (F.le t) le_rfl)
  have hm' : Measurable (residual T δ μ X a (f j) (q j) t) :=
    (ho.sub measurable_const).add (space_meas hdata.predictable (h.heatMeas j) _ _)
  exact hm'.aemeasurable.congr ((smooth_residual sol h op hU j).mono
    (fun _ hw => (hw t ht).symm))

theorem stopped_meas (sol : SchemePath D r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C) (op : Mild.Operator P X T G)
    (hU : ∀ j, Reading P G T (reverseTest T δ (f j)) (U j)) (n j : ℕ) (t : ℝ≥0) :
    AEStronglyMeasurable (stoppedSequence a T n U j t) P :=
  (hU j).at_measurable (fun _ ht => smooth_meas sol h op hU j ht)
    (τ:=fun ω => min t (cut a T n ω))
    (measurable_const.min (cut_meas (scheme_data sol).predictable T n))
    (fun ω => (min_le_right ..).trans (cut_le a T n ω))

omit m in
theorem residual_limit (h : Profiles K e R δ T f q C)
    (ht : t ≤ T) {ω : Ω} (hi : Integrable (ClockRoot.realField a ω) (rect 0 T)) :
    Tendsto (fun j => residual T δ μ X a (f j) (q j) t ω) atTop
      (𝓝 (residual T δ μ X a (V K e R) (heat K e R) t ω)) := by
  have h₀ : (T:ℝ)+δ ∈ Icc δ ((T:ℝ)+δ) :=
    ⟨le_add_of_nonneg_left (NNReal.coe_nonneg _),le_rfl⟩
  exact ((h.endpoint (X t ω) (time_member ht)).sub (h.endpoint μ h₀)).add
    (h.forward ht hi).2.2

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
