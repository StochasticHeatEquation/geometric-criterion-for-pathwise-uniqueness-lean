import DS5R17Pair
import DS5R16Family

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
open DS5.WhitePush (cell up down price physical_pair)
open DS5.Ordered
open DS5.Gate09 (selected)

variable {E : Type v} [n : MeasurableSpace E] {J : ℕ}
    {W : WhiteNoise P F} {ν : Measure E} [IsProbabilityMeasure ν]
    {w₀ : Label (s J) → Sample W ν → ℝ}

structure WhiteFamily (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
    (q H a K A : ℝ) (J : ℕ) (w₀ : Label (s J) → Sample W ν → ℝ)
    (hq : 2 < q) (hk : 0 < K) (C : ℝ) where
  path : Bool → labels (s J) → Origin (Sample W ν) K q J
  stop : ∀ σ i, Stopped (law W ν) (history W ν) (path σ i) H a A
  time : ∀ σ i, ((path σ i).t : ℝ) = i.val.1
  centre : ∀ σ i, (path σ i).x = i.val.2
  weights : ∀ σ i, (stop σ i).w =ᵐ[law W ν] byLabel (s_pos J) w₀ i
  driver_eq : ∀ σ i c V (me : MeasurableSet ((stop σ i).trial.success c V)),
    FarPair.OnWalsh ((stop σ i).trial.label C hq hk (s_pos J) me) (driver W ν)

variable (g : WhiteFamily W ν q H a K A J w₀ hq hk C)

def WhiteFamily.d (σ : Bool) (i : labels (s J)) := (g.stop σ i).trial

def WhiteFamily.θ (i : labels (s J)) :=
  up W ν (g.d true i).t (g.d true i).x (s J)

def WhiteFamily.η (i : labels (s J)) :=
  down W ν (g.d true i).t (g.d true i).x (s J)

def WhiteFamily.linked (X : Paths.Process (Sample W ν)) (k b p₀ R : ℝ) : Prop :=
    ∀ i, let p := g.d true i
      let z' := g.d false i
      let δ := (g.path true i).δ
      z'.cut = g.η i ⁻¹' p.cut ∧
      (∀ᵐ z ∂(law W ν).restrict p.cut,
        z ∈ selected p X (g.θ i) δ (.white (driver W ν)) k b R) ∧
      (∀ᵐ z ∂law W ν, 0 < p.w z → p₀ ≤ (law W ν)[p.gate | history W ν (p.t-(s J).toNNReal)] z) ∧
      (∀ᵐ z ∂law W ν, ∀ r : ℝ≥0, r ≤ 2-p.t →
        p.M (r+p.t) z = gapAt p.cut X p.t (g.θ i) id r z) ∧
      (∀ᵐ z ∂law W ν, ∀ r : ℝ≥0, r ≤ 2-z'.t →
        z'.M (r+z'.t) z = gapAt z'.cut X z'.t id (g.η i) r z) ∧
      Right (law W ν) p.t 2 p.mass ∧ Right (law W ν) p.t 2 z'.mass ∧
      FixedPull (law W ν) p.cut (g.θ i) p.t 2 z'.mass p.mass

variable {X : Paths.Process (Sample W ν)} (small : s J ≤ 1/8)
    (link : g.linked X k b p₀ R)

include link in
theorem WhiteFamily.inside (i : labels (s J)) :
    ∀ᵐ z ∂(law W ν).restrict (g.d true i).cut,
      |DS5.Gate09.coordinate (g.d true i) (.white (driver W ν)) z| ≤ R :=
  (link i).2.1.mono fun _ h => h.2.2.2.2.2

def WhiteFamily.field (sm : s J ≤ 1/8) (ok : g.linked X k b p₀ R) :
    FieldRows (law W ν) (history W ν) q H a K A (s J) w₀ (s_pos J) J g.θ (price R) where
  d := g.d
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
  density := by
    intro i
    have pay := physical_pair W ν (p:=g.d true i) (s_pos J) sm (g.inside ok i)
    exact ⟨pay.2.2.1,pay.2.2.2.1⟩

theorem WhiteFamily.white : (g.field small link).white (driver W ν) hq hk C := by
  refine ⟨g.driver_eq,?_⟩
  intro i j
  have add := (physical_pair W ν (p:=g.d true i) (s_pos J) small (g.inside link i)).2.2.2.2 j
  change ∀ z, whiteCode (driver W ν) (g.θ i z) j = whiteCode (driver W ν) z j +
    volume.real ((whiteRect j).carrier ∩ DS5.Grid.box (((g.path true i).t:ℝ)-s J) (g.path true i).x (s J)) /
      Real.sqrt (volume.real (DS5.Grid.box (((g.path true i).t:ℝ)-s J) (g.path true i).x (s J))) at add
  rw [g.time true i,g.centre true i] at add
  exact ae_of_all _ add

theorem WhiteFamily.opening :
    (g.field small link).opening X (futureWhite (driver W ν)) k b p₀ := by
  intro i
  obtain ⟨cut,sel,start,plus,minus,rp,rn,pull⟩ := link i
  have pair := physical_pair W ν (p:=g.d true i) (s_pos J) small (g.inside link i)
  dsimp only at pair
  unfold WhiteFamily.η at cut
  rw [← cut] at pair
  refine ⟨⟨g.η i,⟨pair.1,pair.2.1,⟨?_,?_,plus⟩,minus,rp,rn,pull⟩⟩,?_,start⟩
  · exact sel.mono fun _ h => h.2.1
  · exact sel.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩
  · exact sel.mono fun _ h => h.2.2.2.2.1

end DS5.RealRows
