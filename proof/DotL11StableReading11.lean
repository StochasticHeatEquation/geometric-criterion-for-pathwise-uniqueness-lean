import DotL11StableMoving11
import DotL11CommonStopped

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.StableMoving11
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open Unified.Local16.ClockRoot (MarkedEquation)

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {i : Stable.Index} {D : MarkedPRM i P F}
    {γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization i.val}
    {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : Unified.Laplace30.State}

theorem profile_onTime_good {f q : ℕ → Shape} {C : ℝ}
    (h : Profiles K e R δ T f q C) (j : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    Mild.Good (Mild.onTime t (fun s => f j ((T:ℝ)+δ-s))) := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ => f j ((T:ℝ)+δ-z.1) z.2) :=
    (h.meas j).comp ((measurable_const.sub (measurable_coe_nnreal_real.comp measurable_fst)).prodMk
      measurable_snd)
  refine ⟨?_,C,?_⟩
  · have ee : Mild.onTime t (fun s => f j ((T:ℝ)+δ-s)) =
        (Prod.fst ⁻¹' Ioc 0 t).indicator (fun z : ℝ≥0 × ℝ => f j ((T:ℝ)+δ-z.1) z.2) := by
      funext z
      by_cases hz : z.1 ∈ Ioc 0 t <;> simp [Mild.onTime,hz]
    rw [ee]
    exact hm.indicator (measurableSet_Ioc.preimage measurable_fst)
  · intro z
    by_cases hz : z.1 ∈ Ioc 0 t
    · rw [Mild.onTime,indicator_of_mem hz]
      have htT := hz.2.trans ht
      have hv : (T:ℝ)+δ-z.1 ∈ Icc δ ((T:ℝ)+δ) :=
        ⟨by linarith [NNReal.coe_le_coe.mpr htT],sub_le_self _ z.1.coe_nonneg⟩
      exact h.bound j _ hv _
    · rw [Mild.onTime,indicator_of_notMem hz,norm_zero]
      exact profiles_nonneg h

/-- Time-prefix restriction of the full integral on the original driver,
proved by subtracting its actual post-prefix compensated process. -/
theorem full_prefix {φ : Mild.Family} {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime T φ)) I)
    {t : ℝ≥0} (ht : t ≤ T) :
    Compensated D (timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime t φ))
       (fun u ω => I (min t u) ω) := by
  have ha := hi.sub (hi.after t)
  convert ha using 1
  · funext z
    by_cases hz : z.2.1 ≤ t
    · by_cases hp : 0 < z.2.1
      · have h₁ : z.2.1 ∈ Ioc 0 t := ⟨hp,hz⟩
        have h₂ : z.2.1 ∈ Ioc 0 T := ⟨hp,hz.trans ht⟩
        simp [Pi.sub_apply,Stable.futureSet,not_lt.mpr hz,timeMarkField,Mild.onTime,h₁,h₂]
      · have h₁ : z.2.1 ∉ Ioc 0 t := fun h => hp h.1
        have h₂ : z.2.1 ∉ Ioc 0 T := fun h => hp h.1
        simp [Pi.sub_apply,Stable.futureSet,not_lt.mpr hz,timeMarkField,Mild.onTime,h₁,h₂]
    · have hlt := lt_of_not_ge hz
      have hn : z.2.1 ∉ Ioc 0 t := fun h => hz h.2
      simp [Pi.sub_apply,Stable.futureSet,hlt,timeMarkField,Mild.onTime,hn]
  · funext u ω
    simp only [Pi.sub_apply]
    ring

/-- Stable branch readings: one actual full compensated process per
deterministic regular profile, all prefix readings through the same operator;
càdlàg is inherited from the canonical PRM integral. -/
theorem stable_reading {f q : ℕ → Shape} {C : ℝ}
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    (h : Profiles K e R δ T f q C) :
    ∃ (G : Mild.Test → Ω → ℝ) (U : ℕ → ℝ≥0 → Ω → ℝ),
      Mild.Operator P X T G ∧
      (∀ j, Compensated D
        (timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime T (reverseTest T δ (f j)))) (U j)) ∧
      ∀ j, Reading P G T (reverseTest T δ (f j)) (U j) := by
  have hsol : MarkedPath D r.scheme γ μ X a := sol
  have hr := Unified.Stable.root_input (show MarkedEquation D r.scheme γ μ X a from
    ⟨hsol.data,hsol.equation⟩)
  obtain ⟨G,hop,hread⟩ := hr.operator T
  have hex (j : ℕ) : ∃ I, Compensated D
      (timeMarkField 1 (amplitude r.scheme γ a) (Mild.onTime T (reverseTest T δ (f j)))) I ∧
      G (Mild.onTime T (reverseTest T δ (f j))) =ᵐ[P] I T :=
    hread _ (profile_onTime_good h j le_rfl)
  choose U hu hU using hex
  refine ⟨G,U,hop,hu,fun j => ⟨?_,?_⟩⟩
  · have he := (hu j).isIntegral.unique (D.integral_spec (hu j).localCost (hu j).predictable)
    filter_upwards [he] with ω hω t ht
    have hh := (D.integral_cadlag (hu j).localCost (hu j).predictable ω).isRightContinuous t
    have e : (fun z => U j z ω) = (fun z => D.integral (hu j).localCost (hu j).predictable z ω) :=
      funext hω
    rw [e]
    exact hh
  · intro t ht
    obtain ⟨I,hI,hG⟩ := hread _ (profile_onTime_good h j ht)
    have hp := full_prefix (hu j) ht
    filter_upwards [hG,hI.unique hp] with ω hg he
    exact hg.trans (by simpa only [min_eq_left ht] using he T)

/-- All exact original L11/R10 requirements for the stable driver. No
supplementary weak identity, stopping property or moment hypothesis. -/
theorem stable_approximation (ok : RootAux.Admissible i.val γ)
    (sol : SchemePath (ClockRoot.Driver.marked D) r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    {f q : ℕ → Shape} {C : ℝ} (h : RegularProfiles K e R δ T f q C) :
    Approximation ok sol hk he hd R T f q := by
  obtain ⟨G,U,hop,hu,hU⟩ := stable_reading sol h.toProfiles
  intro n
  refine ⟨smoothNoise D sol h.toProfiles n,?_ ,smooth_noiseLimit ok sol hk he hd h.toProfiles n⟩
  apply stopped_identification sol h hop hU
  intro j t ht
  filter_upwards [smooth_noise_eq_stopped sol h.toProfiles n j (hu j)] with ω hw
  exact (by simpa only [stoppedSequence,min_comm] using (hw t).symm)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.StableMoving11

namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe v
variable {α γ : ℝ} {r : Regularization α} {T : ℝ≥0}
open Unified.Local16.Strong
open Unified.Laplace30 (ofFixed)

/-- The original branch is proved for every regularization, so the family
over regularLimit is unconditional and does not shrink the parameter range. -/
theorem stable_branch11 (ok : RootAux.Admissible α γ) : Branch.{v} ok r T (α < 2) := by
  intro hα Ω m Q hQ F hC hR D μ X a sol K e R δ hk he hRp hd hδ f q C h
  cases D with
  | white W => exact (lt_irrefl (2:ℝ) hα).elim
  | @marked i J => exact StableMoving11.stable_approximation ok sol hk he hd h

theorem stable_branchFamily11 (ok : RootAux.Admissible α γ) : BranchFamily.{v} ok (α < 2) := by
  intro T hT hT'
  exact Eventually.of_forall fun b => stable_branch11 (r:=ofFixed b) (T:=T) ok

#print axioms stable_branchFamily11
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
