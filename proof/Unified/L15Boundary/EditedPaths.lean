import Unified.L15Boundary.PhysicalRestart
import G19KilledEvent

/-! The cut event can have arbitrarily small probability. No regular
conditional distribution on the ambient sample space is used. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open G23.JointLaw (path)
open SHEUnified.Group19.Killed (Transport transport_id)

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {C : Set Ω} {r : ℝ≥0} {X : Paths.Process Ω} {μ : State}
    {E : Type} [MeasurableSpace E] {N : Ω → E} {ρ : Measure E} {f : Reader E}
    {θ η : Ω → Ω}

/-- Restricted transport and the two cut properties of an edit. Both
directions use the actual future record from the ordinary solution. -/
structure Edit (P : Measure Ω) (F : Filtration ℝ≥0 m) (r : ℝ≥0)
    (N : Ω → E) (C : Set Ω) (θ : Ω → Ω) : Prop where
  cut : MeasurableSet[F r] C
  move : Transport P C θ
  past : ∀ B, MeasurableSet[F r] B → MeasurableSet[F r] (C ∩ θ ⁻¹' B)
  future : ∀ᵐ w ∂P.restrict C, N (θ w) = N w

theorem unedited (P : Measure Ω) (N : Ω → E) (hc : MeasurableSet[F r] C) :
    Edit P F r N C id :=
  ⟨hc,transport_id P C,fun _ h => hc.inter h,ae_of_all _ fun _ => rfl⟩

/-- Both starts are zero on the complement of the cut. -/
def exitAt (C : Set Ω) (X : Paths.Process Ω) (r : ℝ≥0) (θ : Ω → Ω) :=
  C.indicator (fun w => X r (θ w))

theorem Edit.exit_meas (edit : Edit P F r N C θ) (hx : Measurable[F r] (X r)) :
    Measurable[F r] (exitAt C X r θ) := by
  intro B hB
  have inside := edit.past _ (hx hB)
  by_cases z : (0 : State) ∈ B
  · have e : exitAt C X r θ ⁻¹' B = (C ∩ θ ⁻¹' ((X r) ⁻¹' B)) ∪ Cᶜ := by
      ext w
      by_cases hw : w ∈ C <;> simp [exitAt,hw,z]
    rw [e]
    exact inside.union edit.cut.compl
  · have e : exitAt C X r θ ⁻¹' B = C ∩ θ ⁻¹' ((X r) ⁻¹' B) := by
      ext w
      by_cases hw : w ∈ C <;> simp [exitAt,hw,z]
    rw [e]
    exact inside

theorem Physical.edited (law : Physical P F r μ X N ρ f) (edit : Edit P F r N C θ) :
    ∀ᵐ w ∂P.restrict C,
      tail r (path μ X (θ w)) = f (exitAt C X r θ w,N w) ∧
      ∀ v, (f (exitAt C X r θ w,N w)).val v = X (r+v) (θ w) := by
  filter_upwards [ae_restrict_mem (F.le _ _ edit.cut),
    edit.move.pull (p := fun z => tail r (path μ X z) = f (X r z,N z)) law.graph,
    edit.move.pull (p := fun z => ∀ v, (tail r (path μ X z)).val v = X (r+v) z) law.actual,
    edit.future] with w hw eq same after
  have e : tail r (path μ X (θ w)) = f (exitAt C X r θ w,N w) := by
    rw [eq,after,exitAt,indicator_of_mem hw]
  exact ⟨e,fun v => by rw [← e]; exact same v⟩

def starts (C : Set Ω) (X : Paths.Process Ω) (r : ℝ≥0) (θ η : Ω → Ω) :=
  fun w => (exitAt C X r θ w,exitAt C X r η w)

def twoReaders (f : Reader E) : (State × State) × E → Cad × Cad :=
  fun z => (f (z.1.1,z.2),f (z.1.2,z.2))

def paths (μ : State) (X : Paths.Process Ω) (r : ℝ≥0) (θ η : Ω → Ω) :=
  fun w => (tail r (path μ X (θ w)),tail r (path μ X (η w)))

/-- Integrating the conditional two-path law over every past event
contained in C. The first path is the upper one. -/
def ConditionalPair (P : Measure Ω) (F : Filtration ℝ≥0 m) (r : ℝ≥0) (C : Set Ω)
    (μ : State) (X : Paths.Process Ω) (θ η : Ω → Ω) (ρ : Measure E) (f : Reader E) : Prop :=
  ∀ B, MeasurableSet[F r] B → B ⊆ C →
    (P.restrict B).map (paths μ X r θ η) =
      (((P.restrict B).map (starts C X r θ η)).prod ρ).map (twoReaders f)

theorem Physical.joint [IsProbabilityMeasure ρ] (law : Physical P F r μ X N ρ f)
    (mf : Measurable f) (one : Edit P F r N C θ) (two : Edit P F r N C η) :
    ConditionalPair P F r C μ X θ η ρ f := by
  intro B hB sub
  have mx : Measurable[F r] (starts C X r θ η) :=
    (one.exit_meas law.exit).prodMk (two.exit_meas law.exit)
  have my : Measurable (twoReaders f) :=
    (mf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (mf.comp (measurable_fst.snd.prodMk measurable_snd))
  rw [← law.input.joint (F.le r) mx hB,Measure.map_map my
    ((mx.mono (F.le r) le_rfl).prodMk law.input.meas)]
  apply Measure.map_congr
  apply ae_mono (Measure.restrict_mono_set P sub)
  filter_upwards [law.edited one,law.edited two] with w h k
  exact Prod.ext h.1 k.1

theorem Physical.both [IsProbabilityMeasure ρ] (law : Physical P F r μ X N ρ f)
    (mf : Measurable f) {D : Set Ω}
    (plus : Edit P F r N C θ) (minus : Edit P F r N D η) :
    ConditionalPair P F r C μ X θ id ρ f ∧ ConditionalPair P F r D μ X id η ρ f :=
  ⟨law.joint mf plus (unedited P N plus.cut),law.joint mf (unedited P N minus.cut) minus⟩

end SHEUnified.PairFive.Restart
