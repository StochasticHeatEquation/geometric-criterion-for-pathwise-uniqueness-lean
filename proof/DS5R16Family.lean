import DS5R16Killed

/-! A simultaneous realization from the stopped paths. Only the original
    physical data are chosen here. All killed tests use those same paths. -/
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

open DS5.Config (driver probLaw Sample)
variable {ε : ℝ} {he : 0 < ε} {J : ℕ}

structure Family (j : Stable.Index) (q H a K A : ℝ) (J : ℕ)
    (v₀ : Label (s J) → Sample j → ℝ)
    (hq : 2 < q) (hk : 0 < K) (C ε : ℝ) (he : 0 < ε) where
  path : Bool → labels (s J) → Origin (Sample j) K q J
  stop : ∀ σ i, Stopped (probLaw j) (DS5.Config.F j) (path σ i) H a A
  time : ∀ σ i, ((path σ i).t : ℝ) = i.val.1
  centre : ∀ σ i, (path σ i).x = i.val.2
  weights : ∀ σ i, (stop σ i).w =ᵐ[probLaw j] byLabel (s_pos J) v₀ i
  driver_eq : ∀ σ i c V (me : MeasurableSet ((stop σ i).trial.success c V)),
    FarPair.OnStable ((stop σ i).trial.label C hq hk (s_pos J) me) (driver j)
  inside : ∀ i, let p := path true i
    (stop true i).cut ⊆ (DS5.Push.upper j p.t p.x ε (s J) he (s_pos J)).active

variable {v : Label (s J) → Sample j → ℝ}
    (g : Family j q H a K A J v hq hk C ε he)

def Family.actual : Actual j q H a K A (s J) v (s_pos J) J hq hk C ε he where
  d := fun σ i => (g.stop σ i).trial
  time := g.time
  centre := g.centre
  weights := g.weights
  ν := fun σ i => (g.path σ i).ν
  δ := fun i => (g.path true i).δ
  entry := fun i => ae_of_all _ (g.path true i).entry
  ball := fun _ _ _ _ => rfl
  sup := fun σ i _ hr => ae_of_all _ ((g.path σ i).support hr)
  mass := fun _ _ _ _ => ae_of_all _ fun _ => rfl
  pair := fun _ _ _ _ _ _ => ae_of_all _ fun _ => rfl
  driver_eq := g.driver_eq
  inside := g.inside

theorem Family.from_paths {X : Paths.Process (Sample j)} (small : s J ≤ 1/8)
    (link : g.actual.linked X k b p₀) :
    let row := g.actual.field small
    row.marked (driver j) hq hk C (1+ε) ∧
      row.opening X (Group17.StableArray.futureArray (driver j)) k b p₀ :=
  ⟨g.actual.mark small,g.actual.opening small link⟩

/-- After dyadic substitution the only construction is a linked stopped
    family. The driver and terminal experiment are not supplied separately. -/
theorem original_scale {ξ r : ℝ} (ad : RootAux.Admissible j.val γ)
    (clk : B^N = s J) (small : s J ≤ 1/8) {reg : Fixed j.val} (room : Room reg ξ r)
    (make : ∀ (X : Paths.Process (Sample j)) (x : Paths.Field (Sample j)),
      MarkedPath (driver j) reg.scheme γ μ X x →
      ∀ v : Label (s J) → Sample j → ℝ,
        Eligible (DS5.Config.F j) X v (growthHeightExponent j.val γ) β L B C N →
        ∃ g : Family j q H (growthHeightExponent j.val γ+1/2) K A J v hq hk C ε he,
          g.actual.linked X (growthHeightExponent j.val γ) b p₀) :
    MarkedScale.{0} j γ μ q H β K A L B C b p₀ (1+ε) hq hk 1 N J ξ r := by
  apply physical_scale (he:=he) ad (clk.symm ▸ s_pos J) (clk.symm ▸ small)
  refine ⟨reg,room,?_⟩
  intro X x sol
  rw [clk]
  intro v ev
  obtain ⟨g,hg⟩ := make X x sol v ev
  exact ⟨s_pos J,g.actual,hg⟩

#print axioms Family.actual
#print axioms Family.from_paths
#print axioms original_scale
end DS5.RealRows
