import L14Term.Expectation
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal
namespace SHEUnified.L14Term
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ : ℝ} {μ ν : FM}
    {x u : ℕ → ProbabilityMeasure FM} {X U : ProbabilityMeasure FM} {q : ℕ → Coupling}


local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000


theorem upper_on_closed (hx : Tendsto x atTop (𝓝 X)) (hu : Tendsto u atTop (𝓝 U))
    (links : ∀ n, Connects (x n) (u n) (q n))
    {E : Set (FM × FM)} (he : IsClosed E) {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ p, Connects X U p → p.toMeasure.real E ≤ A)
    {η : ℝ} (hp : 0 < η) :
    ∀ᶠ n in atTop, (q n).toMeasure.real E ≤ A + η := by
  by_contra h
  obtain ⟨ψ,hψ,hbad⟩ := frequently_iff_seq_forall.mp
    (show ∃ᶠ n in atTop, ¬(q n).toMeasure.real E ≤ A + η from not_eventually.mp h)
  obtain ⟨p,lim,cp⟩ := joint_limit (q:=q ∘ ψ)
    (hx.comp hψ) (hu.comp hψ) (fun n => links (ψ n))
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim he
  have b := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha).mpr (bound p cp)
  have ep : 0 < A + η := by positivity
  have e := ENNReal.ofReal_lt_ofReal_iff ep |>.mpr (show A < A + η by linarith)
  obtain ⟨n,hn⟩ := (eventually_lt_of_limsup_lt ((hu.trans b).trans_lt e)).exists
  exact hbad n (ENNReal.toReal_le_of_le_ofReal ep.le hn.le)

theorem finite_tail {δ : FM} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (links : ∀ n, Connects (finite i hg (ν+δ) n) (finite i hg ν n) (q n))
    {ε η : ℝ} (he : 0 < ε) (hp : 0 < η) :
    ∀ᶠ n in atTop, (q n).toMeasure.real (tail heat3 ε) ≤ mom δ 4 / ε + η := by
  have hc : IsClosed {z | ε ≤ readGap heat3 z} :=
    isClosed_le continuous_const (readGap_cont heat3)
  have bound := upper_on_closed (finite_tendsto hg (ν+δ)) (finite_tendsto hg ν)
    links hc (div_nonneg (tail_nonneg δ 4) he.le) (fun _ cp => positive_threshold hg cp he) hp
  filter_upwards [bound] with n hn
  exact (measureReal_mono (μ:=(q n).toMeasure)
    (show tail heat3 ε ⊆ {z | ε ≤ readGap heat3 z} from fun z h => (show ε < readGap heat3 z from h).le)).trans hn

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.upper_on_closed
#print axioms SHEUnified.L14Term.finite_tail
