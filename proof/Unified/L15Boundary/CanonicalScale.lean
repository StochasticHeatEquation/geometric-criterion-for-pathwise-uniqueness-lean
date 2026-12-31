import Unified.L15Boundary.CanonicalSetup
import Unified.L15Boundary.SingleScale
import Unified.L15Boundary.GrowthAtPaper
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Ordered DS5.Gate09
open G23.JointLaw (Space)
open DotCM.Canon
namespace SHEUnified.PairFive.Separate.Canonical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
  Space.m Space.prob Space.complete Space.rc
universe w t
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 650
variable {k β L b c C h q H K A d p₀ ξ ξ₀ R γ : ℝ}
  {N J j : ℕ} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {hA : 0 < A}
  {μ : State}

/-- Project the original L09 estimate on the one canonical input used here.
Time, regularization, label and the measurable displacement stay coupled. -/
def Gate (γ L b C ξ₀ d A R p₀ : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → let h := b^N
  ∀ (V : Space.{0}) (W : WhiteNoise V.P V.ℱ) {q H K : ℝ}
    (p : Trial (law W pointLaw) (history W pointLaw) q H (power 2 γ+1/2) K A h)
    {μ : State} {X : Paths.Process (Sample W pointLaw)} {x : Paths.Field (Sample W pointLaw)}
    (reg : Fixed 2), SchemePath (.white (driver W pointLaw)) reg.scheme γ μ X x →
    Screen p X (power 2 γ) L b C N → Room reg (ξ₀*h^(power 2 γ)) 1 →
    ∃ δ : Sample W pointLaw → State, Measurable[history W pointLaw p.t] δ ∧
      (∀ᵐ z ∂law W pointLaw, 0 < p.w z →
        X p.t (plusMap W pointLaw p z) = X p.t z + δ z) ∧
      Ticket p X (plusMap W pointLaw p) δ (.white (driver W pointLaw)) (power 2 γ) d R p₀

/-- Sole remaining input at a label after applying the Gaussian gate.
The inequalities and transfers from the gate are supplied to the constructor. -/
def Post (γ β L b c C ξ₀ d A R p₀ q H K : ℝ) (hq : 2 < q) (hk : 0 < K) (hA : 0 < A)
    (μ : State) (N J : ℕ) : Prop :=
  let h := b^N
  ∀ (hh : 0 < h) (_small : h ≤ 1/8) (_mesh : h = s J)
    (V : Space.{0}) (W : WhiteNoise V.P V.ℱ)
    {X : Paths.Process (Sample W pointLaw)} {x : Paths.Field (Sample W pointLaw)}
    (reg : Fixed 2), SchemePath (.white (driver W pointLaw)) reg.scheme γ μ X x →
    Room reg (ξ₀*h^(power 2 γ)) 1 →
    ∀ (wt : Weights (law W pointLaw) (history W pointLaw) X
        (power 2 γ) β L b c C h N hh) (i : labels h),
    let p := selector wt i q H K A hA
    let θ := plusMap W pointLaw p
    let η := minusMap W pointLaw p
    ∀ (δ : Sample W pointLaw → State) (S : Set (Sample W pointLaw)), Measurable[history W pointLaw p.t] δ →
      (∀ᵐ z ∂law W pointLaw, 0 < p.w z → X p.t (θ z) = X p.t z + δ z) →
      (∀ᵐ z ∂law W pointLaw, z ∈ S → z ∈ selected p X θ δ (.white (driver W pointLaw))
        (power 2 γ) d R ∧ θ z ≠ z) →
      Early p S X (futureWhite (driver W pointLaw)) θ η δ (power 2 γ) d p₀ (densityCap R) →
      ∃ r : Bool → Trial (law W pointLaw) (history W pointLaw) q H (power 2 γ+1/2) K A h,
        Stopped.{0,w} p S X θ η δ J (r true) (r false) ∧
        ∀ u, FarPair.OnWalsh ((r u).label C hq hk hh (null_test _)) (driver W pointLaw)

theorem at_scale (ok : RootAux.Admissible 2 γ)
    (weights : UniformWeights.{0} 2 γ β L b c C μ) (hb : 0 < b) (hN : 1 ≤ N)
    (mesh : b^N = s J) (small : b^N ≤ 1/8) (hξ : 0 < ξ) (h₀ : 0 < ξ₀)
    (gate : Gate γ L b C ξ₀ d A R p₀)
    (post : Post.{w} γ β L b c C ξ₀ d A R p₀ q H K hq hk hA μ N J) (U r₀ : ℝ) :
    ∃ (z : Stage.{0,w} q H (power 2 γ+1/2) β K A C hq hk)
      (X : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (G : GaussianAt z),
      z.h = b^N ∧ WhiteExperiment z X T G γ ξ r₀ (power 2 γ) d U p₀ μ ∧
      Rectangle z T (densityCap R) c := by
  obtain ⟨V,W,reg,X,x,room,room₀,sol,⟨wt⟩⟩ := white_setup ok weights hb hN hξ r₀ h₀
  let p := fun i => selector wt i q H K A hA
  have first (i : labels (b^N)) :=
    gate N hN V W (p i) reg sol (selector_screen wt i q H K A hA) room₀
  choose δ md ord tickets using first
  have hh := pow_pos hb N
  have hu : b^N ≤ 1 := by linarith
  choose S e sel using fun i => from_ticket W pointLaw (p i) hh hu (tickets i)
  choose r pair read using fun i =>
    post hh small mesh V W reg sol room₀ wt i (δ i) (S i) (md i) (ord i) (sel i) (e i)
  let f : Cluster.{0,w} (driver W pointLaw) wt
      (fun i => plusMap W pointLaw (p i)) (fun i => minusMap W pointLaw (p i))
      S δ q H K A d p₀ J hq hk hA (densityCap R) :=
    { p := fun u i => r i u
      event := e
      move := fun i => motion W pointLaw (p i) hh hu i (mesh_time i) rfl (S i) 0
      rows := pair
      read := fun u i => read i u }
  exact ⟨f.stage,X,_,driver W pointLaw,rfl,f.experiment (reg:=reg) room sol mesh small U⟩

end SHEUnified.PairFive.Separate.Canonical

