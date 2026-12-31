import DS5CenteredGrowth
import DS5DetectApply

/-! Uniform thresholds for the physical experiments. The input of each
    experiment contains no ordered-growth or success hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}

open DS5.Ordered
def WhiteExperiment (z : Stage.{u,w} q H a β K A D hq hk)
    (Y : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (W : GaussianAt z)
    (γ ξ r₀ k b R p₀ : ℝ) (μ : State) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = 2 ∧ Shift z T W ∧
  ∃ J : ℕ, z.h = s J ∧ ∃ (reg : Fixed 2) (x : Paths.Field z.Ω), Room reg ξ r₀ ∧
    WhitePath W reg.scheme γ μ Y x ∧
    (∀ s i (me : MeasurableSet ((z.d s i).success (R⁻¹/2) R)),
      FarPair.OnWalsh ((z.d s i).label D hq hk z.hh me) W) ∧
    ∀ i, Before.{u,w} (z.d true i) (z.d false i) Y (T i) (futureWhite W) k b p₀ J

def MarkExperiment (z : Stage.{u,w} q H a β K A D hq hk)
    (Y : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) {j : Stable.Index}
    (D₀ : PoissonAt j z) (γ ξ r₀ k b R p₀ B₀ : ℝ) (μ : State) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = j.val ∧ OneMark z T D₀ B₀ ∧
  ∃ J : ℕ, z.h = s J ∧ ∃ (reg : Fixed j.val) (x : Paths.Field z.Ω), Room reg ξ r₀ ∧
    MarkedPath D₀ reg.scheme γ μ Y x ∧
    (∀ s i (me : MeasurableSet ((z.d s i).success (R⁻¹/2) R)),
      FarPair.OnStable ((z.d s i).label D hq hk z.hh me) D₀) ∧
    ∀ i, Before.{u,w} (z.d true i) (z.d false i) Y (T i) (futureArray D₀) k b p₀ J


theorem choose_scale {T : ℕ → ℝ → ℝ → Prop} {η : ℝ}
    (ok : ∀ J, s J ≤ η → ∃ x y, 0 < x ∧ 0 < y ∧ T J x y) :
    ∃ ξ r : ℝ → ℝ, (∀ h, 0 < ξ h ∧ 0 < r h) ∧
      ∀ J, s J ≤ η → T J (ξ (s J)) (r (s J)) := by
  have inject : Function.Injective s :=
    (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)).injective
  have all (h : ℝ) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ i, h = s i → h ≤ η → T i x y := by
    by_cases existsJ : ∃ i, h = s i ∧ h ≤ η
    · obtain ⟨i,eq,hi⟩ := existsJ
      obtain ⟨x,y,hx,hy,r⟩ := ok i (eq ▸ hi)
      refine ⟨x,y,hx,hy,?_⟩
      intro k e _
      exact (inject (eq.symm.trans e)) ▸ r
    · exact ⟨1,1,one_pos,one_pos,fun i e hi => False.elim (existsJ ⟨i,e,hi⟩)⟩
  choose ξ r good using all
  exact ⟨ξ,r,fun h => ⟨(good h).1,(good h).2.1⟩,fun J hj => (good (s J)).2.2 J rfl hj⟩

theorem white_prepare (hA : 0 ≤ A)
    (g : PhysicalGrowth WhiteEstimate γ b A k H) :
    ∃ (R η : ℝ) (ξ₀ r₀ : ℝ → ℝ), 0 < R ∧ 0 < η ∧ (∀ h, 0 < ξ₀ h ∧ 0 < r₀ h) ∧
      ∀ {K D : ℝ} {hK : 0 < K} (z : Stage.{u,w} q H a β K A D hq hK)
        (Y : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω)
        (N : GaussianAt z) (p₀ : ℝ) (μ : State), z.h ≤ η →
        WhiteExperiment z Y T N γ (ξ₀ z.h) (r₀ z.h) k b R p₀ μ →
        WhiteFrame z Y T N γ (ξ₀ z.h) (r₀ z.h) k b R p₀ μ := by
  obtain ⟨R,η,hr,hη,raw⟩ := white_thresholds hA g
  obtain ⟨ξ₀,r₀,pos,all⟩ := choose_scale raw
  refine ⟨R,η,ξ₀,r₀,hr,hη,pos,?_⟩
  intro K D hk z Y T N p₀ μ hh frame
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,edit,J,hj,reg,x,room,path,driver,rows⟩ := frame
  refine ⟨idx,edit,J,hj,reg,x,room,path,?_,driver,rows⟩
  rw [hj]
  exact all J (hj ▸ hh) reg

theorem mark_prepare (j : Stable.Index) (hA : 0 ≤ A)
    (g : PhysicalGrowth (MarkEstimate j) γ b A k H) :
    ∃ (R η : ℝ) (ξ₀ r₀ : ℝ → ℝ), 0 < R ∧ 0 < η ∧ (∀ h, 0 < ξ₀ h ∧ 0 < r₀ h) ∧
      ∀ {K D : ℝ} {hK : 0 < K} (z : Stage.{u,w} q H a β K A D hq hK)
        (Y : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω)
        (N : PoissonAt j z) (p₀ B₀ : ℝ) (μ : State), z.h ≤ η →
        MarkExperiment z Y T N γ (ξ₀ z.h) (r₀ z.h) k b R p₀ B₀ μ →
        MarkFrame z Y T N γ (ξ₀ z.h) (r₀ z.h) k b R p₀ B₀ μ := by
  obtain ⟨R,η,hr,hη,raw⟩ := mark_thresholds hA g
  obtain ⟨ξ₀,r₀,pos,all⟩ := choose_scale raw
  refine ⟨R,η,ξ₀,r₀,hr,hη,pos,?_⟩
  intro K D hk z Y T N p₀ B₀ μ hh frame
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,edit,J,hj,reg,x,room,path,driver,rows⟩ := frame
  refine ⟨idx,edit,J,hj,reg,x,room,path,?_,driver,rows⟩
  rw [hj]
  exact all J (hj ▸ hh) reg

#print axioms choose_scale
#print axioms white_prepare
#print axioms mark_prepare
end DS5.Grid
