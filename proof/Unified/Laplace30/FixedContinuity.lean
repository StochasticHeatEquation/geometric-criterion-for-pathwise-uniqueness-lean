import Unified.Laplace30.RelativeHeat

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open G23.JointLaw (Block Joint Positive FixedLimit read law_read WhiteLaw MarkedLaw law whiteRecord)
open Group17.StableArray (fullArray fullArray_meas_filtered)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

universe u
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : TopologicalSpace.PseudoMetrizableSpace State :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 210000
variable {α γ L : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}

theorem continuous_from_fixed {D : Type} [MeasurableSpace D] [TopologicalSpace D]
    [BorelSpace D] [SecondCountableTopology D] {sol : State → ProbabilityMeasure (Joint D) → Prop}
    (hlim : FixedLimit sol) (ex : ∀ μ, ∃ R, sol μ R) (ht : 0 < T)
    (proj : ∀ μ R, sol μ R → ∀ (s : Finset Positive) (i : s), i.val.val = T →
      ((R.map (read s)).toMeasure.map fun b => b.1 i) = P μ)
    (hf : Test f L) (cf : Continuous f) :
    Continuous (value P f) := by
  classical
  have co : Continuous (obs f) :=
    FiniteMeasure.continuous_integral_of_continuous_of_norm_le L cf (fun x => by
      rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hf.bound _)
  let s : Finset Positive := {⟨T,ht⟩}
  let i : s := ⟨⟨T,ht⟩,Finset.mem_singleton_self _⟩
  let g : Block D s → State := fun b => b.1 i
  have cg : Continuous g := (continuous_apply i).comp continuous_fst
  let H : Block D s →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (payoff f ∘ g) ((Real.continuous_exp.comp co.neg).comp cg) 1 (fun x => by
      change ‖payoff f (g x)‖ ≤ 1
      rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
      exact hf.payoff_le _)
  have he (μ : State) (R) (hr : sol μ R) :
      (∫ x, H x ∂(R.map (read s)).toMeasure) = value P f μ := by
    rw [value,←proj μ R hr s i rfl,integral_map cg.measurable.aemeasurable
      (show Measurable (payoff f) from hf.obs_meas.neg.exp).aestronglyMeasurable]
    rfl
  apply continuous_iff_seqContinuous.mpr
  intro w μ hw
  apply tendsto_of_subseq_tendsto
  intro n hn
  choose A ha using fun k => ex (w (n k))
  obtain ⟨φ,R,_,hR,hφ⟩ := hlim μ (w ∘ n) (hw.comp hn) A ha s
  have hv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ H
  rw [he _ _ hR] at hv
  exact ⟨φ,hv.congr' (Eventually.of_forall fun k => he _ _ (ha (φ k)))⟩

theorem projected_law {D : Type} [MeasurableSpace D]
    {S : G23.JointLaw.Space.{u}} {X : Paths.Process S.Ω} {a : Paths.Field S.Ω}
    {μ : State} {Z : S.Ω → D} (hm : Measurable Z)
    (hx : Paths.WeakData S.P S.ℱ α μ X a)
    (s : Finset Positive) (i : s) :
    (((law S.P μ X Z).map (read s)).toMeasure.map fun b => b.1 i) =
      S.P.map (X i.val.val) := by
  rw [law_read hx hm]
  let g : S.Ω → Block D s := fun ω => (fun j => X j.val.val ω,Z ω)
  have mg : Measurable g := (measurable_pi_iff.mpr fun j =>
    (hx.adapted _).mono (S.ℱ.le _) le_rfl).prodMk hm
  change (S.P.map g).map _ = _
  rw [Measure.map_map (show Measurable (fun b : Block D s => b.1 i) from
    (measurable_pi_apply i).comp measurable_fst) mg]
  rfl

end Unified.Laplace30
