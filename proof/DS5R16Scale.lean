import DS5R16Field

/-! Single finite experiment from the actual solution, for all original
    eligible weights. The editor never receives the value of the first moment. -/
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

open Unified.Theory07.Killing (Wiener_brownian)
open DS5.Ordered
open Group17.StableArray (futureArray)

def WhiteScale (γ : ℝ) (μ : State) (q H β K A L B C b p₀ : ℝ)
    (hq : 2 < q) (hk : 0 < K) (L₀ : ℝ≥0) (N J : ℕ) (ξ r : ℝ) : Prop :=
  let k := growthHeightExponent 2 γ
  let h := B^N
  ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (W : WhiteNoise P F) (reg : Fixed 2) (X : Paths.Process Ω) (x : Paths.Field Ω)
    (hh : 0 < h), Room reg ξ r ∧ WhitePath W reg.scheme γ μ X x ∧
      ∀ v : Label h → Ω → ℝ, Eligible F X v k β L B C N →
        ∃ (T : labels h → Ω → Ω) (g : FieldRows P F q H (k+1/2) K A h v hh J T L₀),
          g.white W hq hk C ∧ g.opening X (futureWhite W) k b p₀

theorem white_experiment {L₀ : ℝ≥0} {J : ℕ} {ξ r ξ' r' : ℝ}
    (ad : RootAux.Admissible 2 γ)
    (clock : B ^ N = s J) (small : B ^ N ≤ 1/8)
    (less : ξ' ≤ ξ) (more : r ≤ r')
    (pay : Paid.{u} 2 γ β μ L B c C N ξ' r')
    (run : WhiteScale.{u} γ μ q H β K A L B C b p₀ hq hk L₀ N J ξ' r')
    (R : ℝ) :
    let k := growthHeightExponent 2 γ
    ∃ (z : Stage.{u,0} q H (k+1/2) β K A C hq hk) (Y : Paths.Process z.Ω)
      (T : labels z.h → z.Ω → z.Ω) (W : GaussianAt z), z.h = B ^ N ∧
      WhiteExperiment z Y T W γ ξ r k b R p₀ μ ∧ Rectangle z T L₀ c := by
  obtain ⟨Ω,m,P,pr,F,fc,rc,W,reg,X,x,hh,room,orig,run⟩ := run
  obtain ⟨v,e⟩ := pay (d:=.white W) (reg:=reg) (U:=X) (f:=x) room orig
  obtain ⟨T,g,use,open₀⟩ := run v (eligible e)
  let d := g.rows hk clock small
  have one : ∀ s c V (me : ∀ i, MeasurableSet ((d.d s i).success c V)),
      OneDriver (fun i => (d.d s i).label C hq hk hh (me i)) 2 :=
    fun s c V me => Or.inl ⟨rfl,W,fun i => use.1 s i c V (me i)⟩
  let z := d.frame (eligible e) hq hk ad.lower ad.upper one
  refine ⟨z,X,T,W,rfl,?_,d.rectangle e g.density hq hk ad.lower ad.upper one⟩
  refine ⟨rfl,use.2,J,clock,reg,x,smaller_room less more room,orig,?_,?_⟩
  · exact fun s i me => use.1 s i _ _ me
  · intro i
    obtain ⟨⟨η,ed⟩,prf,gate⟩ := open₀ i
    have hit := before_white_of_read (Ω:=Ω) (P:=P) (F:=F) (p:=g.d true i) (D:=C) (hq:=hq) (hk:=hk) (R:=R) (reg:=reg)
      ad orig clock ed prf Wiener_brownian (g.initial hk clock small i) gate
      (fun me => use.1 true i _ _ me)
    exact hit

#print axioms white_experiment

def MarkedScale (j : Stable.Index) (γ : ℝ) (μ : State) (q H β K A L B C b p₀ B₀ : ℝ)
    (hq : 2 < q) (hk : 0 < K) (L₀ : ℝ≥0) (N J : ℕ) (ξ r : ℝ) : Prop :=
  let k := growthHeightExponent j.val γ
  let h := B^N
  ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (W : MarkedPRM j P F) (reg : Fixed j.val) (X : Paths.Process Ω) (x : Paths.Field Ω)
    (hh : 0 < h), Room reg ξ r ∧ MarkedPath W reg.scheme γ μ X x ∧
      ∀ v : Label h → Ω → ℝ, Eligible F X v k β L B C N →
        ∃ (T : labels h → Ω → Ω) (g : FieldRows P F q H (k+1/2) K A h v hh J T L₀),
          g.marked W hq hk C B₀ ∧ g.opening X (futureArray W) k b p₀

theorem marked_experiment {L₀ : ℝ≥0} {J : ℕ} {ξ r ξ' r' : ℝ}
    (ad : RootAux.Admissible j.val γ)
    (clock : B ^ N = s J) (small : B ^ N ≤ 1/8)
    (less : ξ' ≤ ξ) (more : r ≤ r')
    (pay : Paid.{u} j.val γ β μ L B c C N ξ' r')
    (run : MarkedScale.{u} j γ μ q H β K A L B C b p₀ B₀ hq hk L₀ N J ξ' r')
    (R : ℝ) :
    let k := growthHeightExponent j.val γ
    ∃ (z : Stage.{u,0} q H (k+1/2) β K A C hq hk) (Y : Paths.Process z.Ω)
      (T : labels z.h → z.Ω → z.Ω) (W : PoissonAt j z), z.h = B ^ N ∧
      MarkExperiment z Y T W γ ξ r k b R p₀ B₀ μ ∧ Rectangle z T L₀ c := by
  obtain ⟨Ω,m,P,pr,F,fc,rc,W,reg,X,x,hh,room,orig,run⟩ := run
  obtain ⟨v,e⟩ := pay (d:=.marked W) (reg:=reg) (U:=X) (f:=x) room orig
  obtain ⟨T,g,use,open₀⟩ := run v (eligible e)
  let d := g.rows hk clock small
  have one : ∀ s c V (me : ∀ i, MeasurableSet ((d.d s i).success c V)),
      OneDriver (fun i => (d.d s i).label C hq hk hh (me i)) j.val :=
    fun s c V me => Or.inr ⟨j,rfl,W,fun i => use.1 s i c V (me i)⟩
  let z := d.frame (eligible e) hq hk ad.lower ad.upper one
  refine ⟨z,X,T,W,rfl,?_,d.rectangle e g.density hq hk ad.lower ad.upper one⟩
  refine ⟨rfl,use.2,J,clock,reg,x,smaller_room less more room,orig,?_,?_⟩
  · exact fun s i me => use.1 s i _ _ me
  · intro i
    obtain ⟨⟨η,ed⟩,prf,gate⟩ := open₀ i
    have hit := before_marked_of_read (Ω:=Ω) (P:=P) (F:=F) (p:=g.d true i) (D:=C) (hq:=hq) (hk:=hk) (R:=R) (reg:=reg)
      ad orig clock ed prf Wiener_brownian (g.initial hk clock small i) gate
      (fun me => use.1 true i _ _ me)
    exact hit

#print axioms marked_experiment

end DS5.RealRows
