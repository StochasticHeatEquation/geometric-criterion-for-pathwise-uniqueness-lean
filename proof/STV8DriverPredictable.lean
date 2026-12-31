import STV8DriverSource
import Unified.TimeRestart

/-! Return the compensated noise from elapsed time to the physical
filtration, keeping the interval open on the left. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

namespace Elapsed

abbrev atCut (F : Filtration ℝ≥0 m) (t : ℝ≥0) :=
  Shift.filtration (τ:=fun _ => t) (isStoppingTime_const F t)

def restore (t : ℝ≥0) (g : Ω → ℝ≥0 → ℝ → ℝ) (w : Ω) (r : ℝ≥0) (y : ℝ) : ℝ :=
  if t < r then g w (r-t) y else 0

def domain (t : ℝ≥0) : Set (ℝ≥0 × Ω) := Ioi t ×ˢ univ

theorem back :
    @Measurable (domain (Ω:=Ω) t) (ℝ≥0 × Ω)
      (MeasurableSpace.comap Subtype.val F.predictable) (atCut F t).predictable
      (fun z => (z.val.1-t,z.val.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  apply measurable_generateFrom
  rintro _ (⟨A,hA,rfl⟩|⟨s,A,hA,rfl⟩)
  · have he : (fun z : domain (Ω:=Ω) t => (z.val.1-t,z.val.2)) ⁻¹'
        ({⊥} ×ˢ A) = ∅ := by
      ext z
      have hp : 0 < z.val.1 - t := tsub_pos_of_lt z.property.1
      simp [hp.ne']
    rw [he]
    exact MeasurableSet.empty
  · have he : (fun z : domain (Ω:=Ω) t => (z.val.1-t,z.val.2)) ⁻¹'
        (Ioi s ×ˢ A) = Subtype.val ⁻¹' (Ioi (t+s) ×ˢ A) := by
      ext z
      simp only [mem_preimage,mem_prod,mem_Ioi,lt_tsub_iff_left]
    rw [he]
    change MeasurableSet[atCut F t s] A at hA
    rw [atCut,Shift.const] at hA
    exact measurable_subtypeVal (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=t+s) hA)

theorem lift_field
    (h : Measurable[(atCut F t).predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2)) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => restore t g p.1.2 p.1.1 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let S := domain (Ω:=Ω) t
  have ms : MeasurableSet S :=
    measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=t) MeasurableSet.univ
  let e : S × ℝ → (ℝ≥0 × Ω) × ℝ := Prod.map Subtype.val id
  have he : MeasurableEmbedding e := (MeasurableEmbedding.subtypeVal ms).prodMap .id
  let f : S × ℝ → ℝ := fun z => g z.1.val.2 (z.1.val.1-t) z.2
  have hf : Measurable f := h.comp ((back (F:=F) (t:=t)).prodMap (measurable_id (α:=ℝ)))
  have hm := he.measurable_extend hf (g':=fun _ => (0:ℝ)) measurable_const
  convert hm using 1
  ext z
  by_cases hz : t < z.1.1
  · have eq : e (⟨z.1,⟨hz,trivial⟩⟩,z.2) = z := by simp [e]
    rw [← eq,he.injective.extend_apply]
    simp [e,f,restore,hz]
  · have hnr : z ∉ Set.range e := by
      rintro ⟨y,rfl⟩
      exact hz y.1.property.1
    rw [Function.extend_apply' _ _ _ hnr]
    simp [restore,hz]

omit m in
theorem shift_eq (t : ℝ≥0) (zero : ∀ w y, g w 0 y = 0) :
    Shift.shifted (fun _ => t) (mark (restore t g)) = mark g := by
  funext z
  change restore t g z.1 (t + z.2.1) z.2.2.1 * max z.2.2.2 0 = g z.1 z.2.1 z.2.2.1 * max z.2.2.2 0
  by_cases eq : z.2.1 = 0
  · simp [restore,eq,zero]
  · simp [restore,pos_of_ne_zero eq]

end Elapsed
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Elapsed.lift_field
#print axioms DS5.RealRows.Sign.Elapsed.shift_eq
