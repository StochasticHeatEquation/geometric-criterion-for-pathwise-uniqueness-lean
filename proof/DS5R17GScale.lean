import DS5R17GPath
import Actual.WeakExistence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open SHEUnified.Group19.Killed (Right FixedPull)
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

/-- No extra random initial value is used. All finite experiments are built
    on the completed full white record, with the trivial extra coordinate. -/
abbrev unitLaw := Measure.dirac ()
abbrev WhiteSpace (W : WhiteNoise P F) := Sample W unitLaw

def WhiteTable (W : WhiteNoise P F) (γ : ℝ) (μ : State) (q H β K A L B C b p₀ R : ℝ)
    (hq : 2 < q) (hk : 0 < K) (N J : ℕ) (ξ : ℝ) : Prop :=
  let k := growthHeightExponent 2 γ
  ∃ reg : Fixed 2, reg.ξ ≤ ξ ∧
    ∀ (X : Paths.Process (WhiteSpace W)) (x : Paths.Field (WhiteSpace W)),
      WhitePath (driver W unitLaw) reg.scheme γ μ X x →
      ∀ v : Label (s J) → WhiteSpace W → ℝ,
        Eligible (history W unitLaw) X v k β L B C N →
        ∃ g : WhiteFamily W unitLaw q H (k+1/2) K A J v hq hk C, g.linked X k b p₀ R

theorem white_scale {ξ r : ℝ} (ad : RootAux.Admissible 2 γ)
    (clk : B^N = s J) (small : s J ≤ 1/8)
    (phy : WhiteTable W γ μ q H β K A L B C b p₀ R hq hk N J ξ) :
    WhiteScale.{0} γ μ q H β K A L B C b p₀ hq hk (price R) N J ξ r := by
  obtain ⟨reg,less,make⟩ := phy
  obtain ⟨ρ,pr,M,km,f,rep,_⟩ := white_family.{0} reg ad
  have path := DS5.Final.white_path (driver W unitLaw) μ reg.regular ad rep
  have produced : ∃ (X : Paths.Process (WhiteSpace W)) (x : Paths.Field (WhiteSpace W)),
      WhitePath (driver W unitLaw) reg.scheme γ μ X x := ⟨_,_,path⟩
  obtain ⟨X,x,sol⟩ := produced
  have room : Room reg ξ r := ⟨less,fun h => (lt_irrefl _ h).elim⟩
  have pos : 0 < B^N := clk.symm ▸ s_pos J
  refine ⟨WhiteSpace W,inferInstance,law W unitLaw,inferInstance,history W unitLaw,
    inferInstance,inferInstance,driver W unitLaw,reg,X,x,pos,room,sol,?_⟩
  revert pos
  rw [clk]
  intro _ v ev
  obtain ⟨g,hg⟩ := make X x sol v ev
  exact ⟨g.θ,g.field small hg,g.white small hg,g.opening small hg⟩

def WhiteTables (W : WhiteNoise P F) (γ ρ : ℝ) (μ : State) : Prop :=
  let k := growthHeightExponent 2 γ
  let a := k+1/2
  ∀ r β q H : ℝ, ρ < r → r < 1-k → 2*a < β → β < 3-2*r →
    ∀ hq : 2 < q, a < H → q*H < β →
      ∀ L₀ : ℝ, 0 < L₀ → ∃ L ≥ L₀, ∀ I₀ : ℕ, 3 ≤ I₀ → ∃ I ≥ I₀,
      ∀ C : ℝ, 0 < C → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∃ (K : ℝ) (hk : 0 < K) (R p₀ : ℝ), K₀ ≤ K ∧ 0 < p₀ ∧
        ∀ n : ℕ, ∃ N ≥ n+1, ∀ ξ : ℝ, 0 < ξ →
          WhiteTable W γ μ q H β K A L (s I) C b p₀ R hq hk N (I*N) ξ

theorem white_finite_of_tables (ad : RootAux.Admissible 2 γ) (steps : WhiteTables W γ ρ μ) :
    WhiteFinite.{0} γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ L₀ hl
  obtain ⟨L,le,run⟩ := steps r β q H hr hu hlo hhi hq hH hβ L₀ hl
  refine ⟨L,le,?_⟩
  intro I₀ hI
  obtain ⟨I,ge,run⟩ := run I₀ hI
  refine ⟨I,ge,?_⟩
  intro C hc
  obtain ⟨b,A,hb,ha,run⟩ := run C hc
  refine ⟨b,A,hb,ha,?_⟩
  intro K₀ hK
  obtain ⟨K,hk,R,p₀,large,hp,scale⟩ := run K₀ hK
  refine ⟨K,hk,price R,p₀,large,hp,?_⟩
  intro n
  obtain ⟨N,hn,table⟩ := scale n
  have clk := mesh_clock (hI.trans ge) N (show 1 ≤ N by omega)
  exact ⟨N,hn,fun ξ r hξ _ =>
    white_scale ad clk.2.1 (clk.2.1 ▸ clk.2.2) (table ξ hξ)⟩

def GaussianRows (γ ρ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 → ∀ {Ξ : Type} [m' : MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous]
    (W : WhiteNoise Q G), WhiteTables W γ ρ μ

theorem white_of_tables {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (gain : UnitGain.{0} 2 γ)
    (rows : GaussianRows γ ρ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y := by
  apply white_detection hg witness hr gain
  intro μ hμ
  obtain ⟨Ξ,m',Q,pr,G,comp,rc,V,_⟩ :=
    SHEClosed.Actual.Tight.gaussian_nonempty μ hμ hg.1 hg.2
  exact white_finite_of_tables ⟨by norm_num,le_rfl,hg.1,hg.2⟩ (rows μ hμ V)

end DS5.RealRows
