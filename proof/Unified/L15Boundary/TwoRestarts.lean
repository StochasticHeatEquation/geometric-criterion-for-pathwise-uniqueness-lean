import Unified.L15Boundary.EditInverse
import Unified.L15Boundary.ElapsedTransfer

/-! One reference trajectory and one edit/inverse at each label. Only
the two invocations of the upstream elapsed-time estimate are left as
rules. In particular the conditional joint restart laws are proved. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b c C c₂ C₂ : ℝ}
    {μ : State} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    [StandardBorelSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ] {N : ℝ≥0 → Ω → E}
    {sol : Family E} {L : Laws E} {f : Reader E}

/-- The plus and minus cut are on the same ordinary trajectory X.
The last two fields are the exact use of the L17 conclusion on each
restart once its joint law, path order and exit data are supplied. -/
structure AtLabel (p n : Trial P F q H a K A h) (μ : State) (X : Paths.Process Ω)
    (N : ℝ≥0 → Ω → E) (ρ : Measure E) (f : Reader E)
    (θ η : Ω → Ω) (δ : Ω → State) (b c C c₂ C₂ : ℝ) : Prop where
  edit : Swap P F p.t (N p.t) p.cut n.cut θ η
  exit : ExitData p X θ id δ b
  minusMass : ∀ᵐ w ∂P, ∀ v : ℝ≥0, v ≤ 2-n.t →
    n.M (v+n.t) w = gapAt n.cut X n.t id η v w
  positive : ExitData p X θ id δ b →
    OrderedRestart P F p.t p.cut μ X θ id (N p.t) ρ f → Transferred p X θ id c C c₂ C₂
  negative : ExitData n X id η (δ ∘ η) b →
    OrderedRestart P F n.t n.cut μ X id η (N n.t) ρ f → Transferred n X id η c C c₂ C₂

theorem AtLabel.read [F.IsComplete P]
    (data : AtLabel p n μ X N ρ f θ η δ b c C c₂ C₂)
    (time : n.t = p.t) (reader : RepresentsFamily sol ρ L f)
    (law : ∀ r, Physical P F r μ X (N r) ρ f) :
    ReadAt p c C c₂ C₂ ∧ ReadAt n c C c₂ C₂ := by
  have back := backward_exits data.edit time data.exit data.minusMass
  have inv : Edit P F n.t (N n.t) n.cut η := by
    rw [time]
    exact data.edit.backward
  have plus := (law p.t).orderedRestart reader data.edit.forward
    (unedited P (N p.t) p.mc) data.exit.order
  have minus := (law n.t).orderedRestart reader
    (unedited P (N n.t) n.mc) inv back.order
  exact ⟨data.exit.read (data.positive data.exit plus),back.read (data.negative back minus)⟩

universe w
variable {β D : ℝ} {hq : 2 < q} {hk : 0 < K}

/-- All regularized exits arise from one original solution and one
family of readers, before selecting the sign or label. -/
def AllLabels (z : Stage.{u,w} q H a β K A D hq hk) (μ : State)
    (b c C c₂ C₂ : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  ∃ (X : Paths.Process z.Ω) (E : Type) (_ : MeasurableSpace E) (_ : StandardBorelSpace E)
    (N : ℝ≥0 → z.Ω → E) (ρ : Measure E) (_ : IsProbabilityMeasure ρ)
    (L : Laws E) (f : Reader E) (sol : Family E),
    RepresentsFamily sol ρ L f ∧
    (∀ r, Physical z.P z.F r μ X (N r) ρ f) ∧
    ∀ i, ∃ θ η δ, AtLabel (z.d true i) (z.d false i) μ X N ρ f θ η δ b c C c₂ C₂

theorem AllLabels.read {z : Stage.{u,w} q H a β K A D hq hk}
    (data : AllLabels z μ b c C c₂ C₂) : z.paper c C c₂ C₂ := by
  letI := z.m
  letI := z.pr
  letI := z.fc
  obtain ⟨X,E,mE,st,N,ρ,pr,L,f,sol,family,law,labels⟩ := data
  intro sign i
  obtain ⟨θ,η,δ,atLabel⟩ := labels i
  have time : (z.d false i).t = (z.d true i).t :=
    NNReal.eq ((z.time false i).trans (z.time true i).symm)
  have out := atLabel.read time family law
  cases sign with
  | false => exact out.2
  | true => exact out.1

set_option maxHeartbeats 2600000 in
theorem detection_restart {ι : Type v} (ha : 0 < a) (hH : a < H) (gap : q * H < β)
    (z : ι → Stage.{u,w} q H a β K A D hq hk) {c₀ s : ℝ}
    (hc : 0 < c₀) (hC : 0 < C) (h₂ : 0 < c₂) (hC₂ : 0 < C₂) (hs : 0 < s)
    (data : ∀ i, (z i).h < s → AllLabels (z i) μ b (c₀/2) C c₂ C₂) :
    0 < c₀/2 ∧ 0 < C ∧ 0 < c₂ ∧ 0 < C₂ ∧
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ ≤ 1/8 ∧ δ < s ∧
      ∀ i, (z i).h ≤ δ →
        (z i).transfer (c₀/2) C c₂ C₂ ∧ (z i).both (c₀/2) C L :=
  detection_from_paper ha hH gap z hc hC h₂ hC₂ hs (fun i hi => (data i hi).read)

end SHEUnified.PairFive.Restart
