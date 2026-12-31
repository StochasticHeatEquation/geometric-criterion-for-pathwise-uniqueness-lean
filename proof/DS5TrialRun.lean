import DS5DriverEdit

/-! Actual pre-limit trial inputs. Both the law of the edit and the
    conditional success test refer to the specified same path and driver.
    No success probability, likelihood-square or separation input. -/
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

structure Before (p n : Trial P F q H a K A h) (X : Paths.Process Ω) (θ : Ω → Ω)
    (fut : ℝ≥0 → Ω → E) (k b p₀ : ℝ) (J : ℕ) : Prop where
  detail : ∃ η δ, EditsAt p n X fut θ η δ b ∧
    (∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w)) ∧
    ∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
      (B : ℝ≥0 → Ξ → ℝ), IsBrownianReal B Q ∧ InitialMean p δ B Q J
  start : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w

def WhiteFrame (z : Stage.{u,w} q H a β K A D hq hk)
    (Y : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) (W : GaussianAt z)
    (γ ξ r₀ k b R p₀ : ℝ) (μ : State) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = 2 ∧ Shift z T W ∧
  ∃ J : ℕ, z.h = s J ∧ ∃ (reg : Fixed 2) (x : Paths.Field z.Ω), Room reg ξ r₀ ∧
    WhitePath W reg.scheme γ μ Y x ∧
    DeterministicGrowth (WhiteLaw.{0} reg.regular γ) reg ξ r₀ k b A H R J ∧
    (∀ s i (me : MeasurableSet ((z.d s i).success (R⁻¹/2) R)),
      FarPair.OnWalsh ((z.d s i).label D hq hk z.hh me) W) ∧
    ∀ i, Before.{u,w} (z.d true i) (z.d false i) Y (T i) (futureWhite W) k b p₀ J

def MarkFrame (z : Stage.{u,w} q H a β K A D hq hk)
    (Y : Paths.Process z.Ω) (T : labels z.h → z.Ω → z.Ω) {j : Stable.Index}
    (D₀ : PoissonAt j z) (γ ξ r₀ k b R p₀ B₀ : ℝ) (μ : State) : Prop :=
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  z.α = j.val ∧ OneMark z T D₀ B₀ ∧
  ∃ J : ℕ, z.h = s J ∧ ∃ (reg : Fixed j.val) (x : Paths.Field z.Ω), Room reg ξ r₀ ∧
    MarkedPath D₀ reg.scheme γ μ Y x ∧
    DeterministicGrowth (MarkedLaw.{0} (α:=j) reg.regular γ) reg ξ r₀ k b A H R J ∧
    (∀ s i (me : MeasurableSet ((z.d s i).success (R⁻¹/2) R)),
      FarPair.OnStable ((z.d s i).label D hq hk z.hh me) D₀) ∧
    ∀ i, Before.{u,w} (z.d true i) (z.d false i) Y (T i) (futureArray D₀) k b p₀ J

theorem white_run (ad : RootAux.Admissible 2 γ) (scale : a = k+1/2)
    (hb : 0 < b) (hA : 0 < A) (hR : 0 < R) (hh : z.h ≤ 1/8)
    (loss : ∀ J, lossBound J K q A ≤ 1/8)
    (frame : WhiteFrame z Y T₀ W γ ξ r₀ k b R p₀ μ) :
    CutRun z μ Y T₀ 2 γ ξ r₀ k b (R⁻¹/2) R (R⁻¹/2) p₀ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,_,J,hj,reg,x,room,path,growth,driver,rows⟩ := frame
  refine ⟨idx,x,Or.inl ⟨rfl,reg,W,room,path,driver,?_⟩⟩
  intro i
  obtain ⟨η,δ,edit,prof,Ξ,m,Q,pr,B,hB,mean⟩ := (rows i).detail
  refine ⟨η,δ,edit,prof,(rows i).start,?_⟩
  exact white_use ad path edit.exit edit.plusRight prof hB mean scale hj hh hb hA.le hq hk hR
    (loss J) growth

theorem marked_run {B₀ : ℝ} (ad : RootAux.Admissible j.val γ) (scale : a = k+1/2)
    (hb : 0 < b) (hA : 0 < A) (hR : 0 < R) (hh : z.h ≤ 1/8)
    (loss : ∀ J, lossBound J K q A ≤ 1/8)
    (frame : MarkFrame z Y T₀ D₀ γ ξ r₀ k b R p₀ B₀ μ) :
    CutRun z μ Y T₀ j.val γ ξ r₀ k b (R⁻¹/2) R (R⁻¹/2) p₀ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨idx,_,J,hj,reg,x,room,path,growth,driver,rows⟩ := frame
  refine ⟨idx,x,Or.inr ⟨j,rfl,reg,D₀,room,path,driver,?_⟩⟩
  intro i
  obtain ⟨η,δ,edit,prof,Ξ,m,Q,pr,B,hB,mean⟩ := (rows i).detail
  refine ⟨η,δ,edit,prof,(rows i).start,?_⟩
  exact marked_use ad path edit.exit edit.plusRight prof hB mean scale hj hh hb hA.le hq hk hR
    (loss J) growth

theorem map_of_run (run : CutRun z μ Y T₀ α γ ξ r₀ k b c C c₂ p₀) :
    letI := z.m
    ∀ i, Measurable (T₀ i) := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  letI := z.rc
  obtain ⟨_,x,br⟩ := run
  intro i
  rcases br with ⟨_,reg,W,room,path,_,ed⟩ | ⟨j,_,reg,J,room,path,_,ed⟩
  · obtain ⟨η,δ,s⟩ := ed i
    exact s.edits.edit.map
  · obtain ⟨η,δ,s⟩ := ed i
    exact s.edits.edit.map

#print axioms white_run
#print axioms marked_run
#print axioms map_of_run
end DS5.Grid
