import DS5V10Detection

/-! The chosen admissible law can depend on the window, K and the
regularization sequence. In particular the limit is not selected before
the growth thresholds. No positivity of conditional variance and no
success probability are among the premises. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open DS5.Grid DS5.Detection SHEUnified.DC30
open G23.JointLaw (Space)
open scoped NNReal ENNReal
namespace DS5.V10
set_option maxHeartbeats 4500000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {ρ γ : ℝ} {j : Stable.Index}

def WhiteSupply (γ ρ : ℝ) (μ : State) : Prop :=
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
        (N : ∀ i, GaussianAt (Z i)) (L : ℝ≥0) (p₀ m₀ σ : ℝ)
        (S : Space.{v}) (N₀ : WhiteNoise S.P S.ℱ)
        (Y₀ : Paths.Process S.Ω) (u₀ : Paths.Field S.Ω),
        K₀ ≤ K ∧ 0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
        (∀ i, (Z i).h < min σ η →
          WhiteExperiment (Z i) (Xₙ i) (Tₙ i) (N i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ μ) ∧
        (∀ i, (Z i).h < min σ η → Rectangle (Z i) (Tₙ i) L m₀) ∧
        Gaussian.Solution N₀ γ μ Y₀ u₀ ∧
        AtTwo Z Xₙ (fun i => letI := (Z i).m; letI := (Z i).pr; whiteCode (N i))
          S.P Y₀ (whiteCode N₀)

theorem white_admissible_of_supply
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (gain : UnitGain.{0} 2 γ)
    (supply : ∀ μ : State, μ ≠ 0 → WhiteSupply.{u,w,v} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{v}) (N₀ : WhiteNoise S.P S.ℱ)
         (Y₀ : Paths.Process S.Ω) (u₀ : Paths.Field S.Ω),
        Gaussian.Solution N₀ γ μ Y₀ u₀ ∧ detected S.P (whiteInput N₀) Y₀ := by
  intro μ hμ
  let k := growthHeightExponent 2 γ
  let a := k + 1/2
  have hk : 0 < k := growth_height_positive (by norm_num : 1 < (2:ℝ)) le_rfl hg.2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨r,β,q,H,hr₁,hr₂,hβ₁,hβ₂,hq,hH,hβ⟩ :=
    detection_parameters hr (show a = k+1/2 from rfl) ha
  obtain ⟨b,A,hb,hA,src⟩ := supply μ hμ r β q H hr₁ hr₂ hβ₁ hβ₂ hq hH hβ
  have g := white_growth hg.1 hg.2 hr hb hA hH gain
  obtain ⟨R,η,ξ₀,R₀,hR,hη,pos,prep⟩ :=
    white_prepare.{u,w} (a:=a) (β:=β) (hq:=hq) hA.le g
  obtain ⟨K₀,hK,loss⟩ := DS5.Cut.uniform_K hq hA.le
  obtain ⟨K,D,hK',Z,Xₙ,Tₙ,N,L,p₀,m₀,σ,S,N₀,Y₀,u₀,le,hp,hm,hs,mesh,data,tests,sol,law⟩ :=
    src R η K₀ ξ₀ R₀ hR hη hK pos
  refine ⟨S,N₀,Y₀,u₀,sol,?_⟩
  have frame (i : ℕ) (hi : (Z i).h < min σ η) :=
    prep (Z i) (Xₙ i) (Tₙ i) (N i) p₀ μ (lt_min_iff.mp hi).2.le (data i hi)
  have out : detected S.P (whiteInput N₀) Y₀ ∧
      WhiteSeparation.{0} γ μ ∧ ¬ Gaussian.PathwiseUnique.{0} γ μ :=
    white_application (ξ₀:=ξ₀) (R₀:=R₀) (k:=k) (a:=a) (Z:=Z) (Xₙ:=Xₙ)
      (Tₙ:=Tₙ) (L:=L) sol hg rfl rfl hH hβ hb hA hR hp
      (lt_min hs hη) hm (loss K le).2 mesh N frame tests law
  exact out.1

#print axioms WhiteSupply
#print axioms white_admissible_of_supply
end DS5.V10
