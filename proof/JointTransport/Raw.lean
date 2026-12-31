import JointTransport.Transfer
import Mathlib.MeasureTheory.Function.Floor

/- Recover the joint law with all finite-window count versions from the
joint law of (path,N) alone. The windows need not form a countable set.
Equality holds for each measurable event separately. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Local16.Strong
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (path path_meas)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    [e : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d} {a : Index}

def eventsAgree (P : Measure Ω) (f g : Ω → E) : MeasurableSpace E where
  MeasurableSet' s := ∀ᵐ w ∂P, f w ∈ s ↔ g w ∈ s
  measurableSet_empty := ae_of_all _ fun _ => Iff.rfl
  measurableSet_compl _ h := h.mono fun _ hw => not_congr hw
  measurableSet_iUnion s h := by
    filter_upwards [ae_all_iff.mpr h] with w hw
    simp only [mem_iUnion,hw]

def readMarks (a : Index) (z : E × Measure Point) : E × MarkSignal a :=
  (z.1,z.2,fun A => ⌊(z.2 A.carrier).toReal⌋₊)

theorem readMarks_meas (a : Index) :
    Measurable (readMarks (E:=E) a) :=
  measurable_fst.prodMk (measurable_snd.prodMk (measurable_pi_iff.mpr fun A =>
    ((Measure.measurable_coe A.measurable).comp measurable_snd).ennreal_toReal.nat_floor))

theorem mark_versions (D : MarkedPRM a P F) {x : Ω → E} (mx : Measurable x) :
    P.map (fun w => (x w,markSignal D w)) =
      (P.map (fun w => (x w,D.N w))).map (readMarks a) := by
  let f := fun w => (x w,markSignal D w)
  let g := fun w => readMarks a (x w,D.N w)
  have mf : Measurable f := mx.prodMk (mark_meas D)
  have mh : Measurable (fun w => (x w,D.N w)) := mx.prodMk (mark_meas D).fst
  have mg : Measurable g := (readMarks_meas a).comp mh
  have agree : (inferInstance : MeasurableSpace (E × MarkSignal a)) ≤ eventsAgree P f g := by
    have hs : (inferInstance : MeasurableSpace (Window a → ℕ)) ≤
        eventsAgree P (fun w => (f w).2.2) (fun w => (g w).2.2) := by
      refine iSup_le fun A => ?_
      rintro _ ⟨B,_,rfl⟩
      change ∀ᵐ w ∂P, D.count A w ∈ B ↔ ⌊(D.N w A.carrier).toReal⌋₊ ∈ B
      filter_upwards [D.version A] with w hw
      simp [hw]
    have hp : (inferInstance : MeasurableSpace (MarkSignal a)) ≤
        eventsAgree P (fun w => (f w).2) (fun w => (g w).2) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨B,_,rfl⟩
        exact ae_of_all _ fun _ => Iff.rfl
      · rintro _ ⟨B,hB,rfl⟩
        exact hs B hB
    refine sup_le ?_ ?_
    · rintro _ ⟨B,_,rfl⟩
      exact ae_of_all _ fun _ => Iff.rfl
    · rintro _ ⟨B,hB,rfl⟩
      exact hp B hB
  rw [Measure.map_map (readMarks_meas a) mh]
  change P.map f = P.map g
  ext A hA
  rw [Measure.map_apply mf hA,Measure.map_apply mg hA]
  apply measure_congr
  have he : ∀ᵐ w ∂P, f w ∈ A ↔ g w ∈ A := agree A hA
  filter_upwards [he] with w hw using hw

variable [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {D : MarkedPRM a P F} {J : MarkedPRM a Q G}
    {μ : FiniteMeasure ℝ} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {y : Δ → Cad}

theorem transfer_joint_solution_raw_mark (h : Stable.LocalSolution D γ μ X u)
    (ha : Adapted G (track y))
    (hl : P.map (fun w => (path μ X w,D.N w)) = Q.map (fun z => (y z,J.N z))) :
    Stable.LocalSolution J γ μ (track y) (leftDensity (track y)) := by
  apply transfer_joint_solution_mark h ha
  rw [mark_versions D (path_meas h.paths.weakData),mark_versions J (track_meas ha),hl]

end Unified.JointTransport

#check @Unified.JointTransport.readMarks_meas
#print axioms Unified.JointTransport.readMarks_meas
#check @Unified.JointTransport.mark_versions
#print axioms Unified.JointTransport.mark_versions
#check @Unified.JointTransport.transfer_joint_solution_raw_mark
#print axioms Unified.JointTransport.transfer_joint_solution_raw_mark
