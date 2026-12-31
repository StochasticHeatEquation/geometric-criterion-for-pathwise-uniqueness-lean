import Unified.VisitPair.Drivers
import Unified.ManyLog.Many

/- Deterministic restart of the two original paths at an arbitrary cut.
   The same reader also realizes any two deterministic starts on the
   given physical space. The law below is constructed, never assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}

open SHEClosed.Actual.Tight.Series (measure_order_closed)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

section
variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ms} {X Y : Paths.Process Ω} {μ ν : State}
  {z z' : Paths.Field Ω} {b : Strong.Fixed α} {L : ClockRoot.Driver P F α}

structure Record [F.IsComplete P] [F.IsRightContinuous] (L : ClockRoot.Driver P F α) (b : Strong.Fixed α) (γ : ℝ)
    (X Y : Paths.Process Ω) (s t : ℝ≥0) where
  D : Type
  [space : MeasurableSpace D]
  ρ : Measure D
  [prob : IsProbabilityMeasure ρ]
  N : Ω → D
  f : State × D → State
  T : Ω → D
  hp : MeasurePreserving T P ρ
  cut : Cut P ρ X Y s (s+t) N f
  solve : ∀ a : State, ∃ U v, SchemePath L b.scheme γ a U v ∧
    ∀ ω, U t ω = f (a,T ω)

attribute [instance] Record.space Record.prob

theorem record [F.IsComplete P] [F.IsRightContinuous]
    (ha : RootAux.Admissible α γ) (x : SchemePath L b.scheme γ μ X z)
    (y : SchemePath L b.scheme γ ν Y z') (s t : ℝ≥0) :
    Nonempty (Record L b γ X Y s t) := by
  cases L with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,hw⟩ := Strong.white_regular_input.{w} b.regular ha
    obtain ⟨hp,hs⟩ := hw W
    refine ⟨⟨_,ρ,_,_,_,hp,white_cut (b:=b) x y hf s t,?_⟩⟩
    intro a
    exact ⟨_,_,(hs a).1,fun _ => rfl⟩
  | @marked δ N =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,hw⟩ := Strong.marked_regular_input.{w} δ b.regular ha
    obtain ⟨hp,hs⟩ := hw N
    refine ⟨⟨_,ρ,_,_,_,hp,marked_cut (b:=b) x y hf s t,?_⟩⟩
    intro a
    exact ⟨_,_,(hs a).1,fun _ => rfl⟩

variable {D : Type} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
    {s t : ℝ≥0} {N : Ω → D} {f : State × D → State}

/- Transfer the actual measure order, so the subincrement can be read
    on every Borel set using one and the same event. -/
omit [IsProbabilityMeasure P] in
theorem compare_measures (r : Cut P ρ X Y s t N f)
    {U V : Starts → State} (mu : Measurable U) (mv : Measurable V)
    (ho : ∀ᵐ ω ∂P, (U (past X Y s ω)).toMeasure ≤ (V (past X Y s ω)).toMeasure) :
    ∀ᵐ ω ∂P, (f (U (past X Y s ω),N ω)).toMeasure ≤
      (f (V (past X Y s ω),N ω)).toMeasure := by
  let good := {a : Starts × D | (f (U a.1,a.2)).toMeasure ≤ (f (V a.1,a.2)).toMeasure}
  have mg : MeasurableSet good :=
    ((r.read.comp ((mu.comp measurable_fst).prodMk measurable_snd)).prodMk
      (r.read.comp ((mv.comp measurable_fst).prodMk measurable_snd)))
        measure_order_closed.measurableSet
  have main : ∀ᵐ a ∂P.map (fun ω => (past X Y s ω,N ω)), a ∈ good := by
    rw [r.split]
    apply (ae_map_iff (r.mpast.prodMap measurable_id).aemeasurable mg).mpr
    apply (Measure.ae_prod_iff_ae_ae (mg.preimage (r.mpast.prodMap measurable_id))).mpr
    filter_upwards [ho] with ω hw
    exact r.ordered _ _ hw
  exact (ae_map_iff (r.mpast.prodMk r.noise).aemeasurable mg).mp main

/-- Equality of ordinary expectations for records including the past
    mask. The inner conditional average is integrable as a consequence. -/
theorem read_integral (r : Cut P ρ X Y s t N f) {k : Starts × D → ℝ}
    (mk : Measurable k) (ik : Integrable (fun ω => k (past X Y s ω,N ω)) P) :
    Integrable (fun ω => ∫ i, k (past X Y s ω,i) ∂ρ) P ∧
    (∫ ω, ∫ i, k (past X Y s ω,i) ∂ρ ∂P) = ∫ ω, k (past X Y s ω,N ω) ∂P := by
  have ma := (r.mpast.prodMk r.noise).aemeasurable (μ:=P)
  have mb := (r.mpast.prodMap (show Measurable (id : D → D) from measurable_id)).aemeasurable
    (μ:=P.prod ρ)
  have h : Integrable k (P.map (fun ω => (past X Y s ω,N ω))) :=
    (integrable_map_measure mk.aestronglyMeasurable ma).mpr ik
  rw [r.split,integrable_map_measure mk.aestronglyMeasurable mb] at h
  change Integrable (fun p : Ω × D => k (Prod.map (past X Y s) id p)) (P.prod ρ) at h
  have e := integral_map ma mk.aestronglyMeasurable
  rw [r.split, integral_map mb mk.aestronglyMeasurable, integral_prod _ h] at e
  exact ⟨h.integral_prod_left,e⟩
end
end Unified.ManySamples
