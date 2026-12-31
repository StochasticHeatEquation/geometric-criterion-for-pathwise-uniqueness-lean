import Unified.Local16.BiasPrefixWeakActual
import L28AtTwo.Trials
import DS5StableLimit

/-! Original experiments without any limiting law or terminal test premise.
   The thresholds remain uniform in the initial probability spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels)
open DS5.Grid DS5.Detection DS5.Grid.AtTwoProof
open G23.JointLaw (Space)
open scoped NNReal ENNReal
namespace DS5.RealRows
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {ρ γ : ℝ} {j : Stable.Index}

def WhiteMeshes (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent 2 γ
  let a := k + 1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      ∀ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R → 0 < η → 1 ≤ K₀ →
        (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) →
      ∃ (K D : ℝ) (hk : 0 < K) (Z : ℕ → Stage.{u,w} q H a β K A D hq hk)
        (Xₙ : ∀ i, Paths.Process (Z i).Ω)
        (Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
        (N : ∀ i, GaussianAt (Z i)) (L : ℝ≥0) (p₀ m₀ σ : ℝ),
        K₀ ≤ K ∧ 0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
        (∀ i, (Z i).h < min σ η →
          WhiteExperiment (Z i) (Xₙ i) (Tₙ i) (N i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ μ) ∧
        (∀ i, (Z i).h < min σ η → Rectangle (Z i) (Tₙ i) L m₀)

def MarkedMeshes (j : Stable.Index) (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent j.val γ
  let a := k + 1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      ∀ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R → 0 < η → 1 ≤ K₀ →
        (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) →
      ∃ (K D : ℝ) (hk : 0 < K) (Z : ℕ → Stage.{u,w} q H a β K A D hq hk)
        (Xₙ : ∀ i, Paths.Process (Z i).Ω)
        (Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
        (N : ∀ i, PoissonAt j (Z i)) (L : ℝ≥0) (p₀ m₀ σ B₀ : ℝ),
        K₀ ≤ K ∧ 0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
        (∀ i, (Z i).h < min σ η →
          MarkExperiment (Z i) (Xₙ i) (Tₙ i) (N i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ B₀ μ) ∧
        (∀ i, (Z i).h < min σ η → Rectangle (Z i) (Tₙ i) L m₀)

variable {q H a β K A D k b R p₀ B₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {z : Stage.{u,w} q H a β K A D hq hk}
    {X : Paths.Process z.Ω} {T : labels z.h → z.Ω → z.Ω} {μ : State}
    {W : GaussianAt z} {N : PoissonAt j z} {f g : ℝ → ℝ}

theorem white_keep (run : WhiteExperiment z X T W γ (fineXi f z.h)
    (farRadius g z.h) k b R p₀ μ) :
    WhiteExperiment z X T W γ (f z.h) (g z.h) k b R p₀ μ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,edit,J,hj,reg,x,room,path,drive,before⟩ := run
  exact ⟨idx,edit,J,hj,reg,x,keep_room z.hh room,path,drive,before⟩

theorem marked_keep (run : MarkExperiment z X T N γ (fineXi f z.h)
    (farRadius g z.h) k b R p₀ B₀ μ) :
    MarkExperiment z X T N γ (f z.h) (g z.h) k b R p₀ B₀ μ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,edit,J,hj,reg,x,room,path,drive,before⟩ := run
  exact ⟨idx,edit,J,hj,reg,x,keep_room z.hh room,path,drive,before⟩

#print axioms white_keep
#print axioms marked_keep
end DS5.RealRows
