import DF5R3JumpFull
import Unified.RenewRestart

/-! A single conditional law at the deterministic cut, and a single pair of
solutions realizing it on each good fibre. Evaluation at all nonnegative
real times is taken *after* obtaining the full law. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Decode Lifting

abbrev PairState := FiniteMeasure ℝ × FiniteMeasure ℝ

def atPair {U : Type*} (t : ℝ≥0) (p : PairFull U) : PairState :=
  (p.1.1 t,p.2.1 t)

theorem atPair_meas {U : Type*} [MeasurableSpace U] (t : ℝ≥0) :
    Measurable (atPair (U:=U) t) :=
  ((measurable_pi_apply t).comp measurable_fst.fst).prodMk
    ((measurable_pi_apply t).comp measurable_snd.fst)

theorem atPair_map {Ω B U : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace U]
    {P : Measure Ω} {K : Kernel B (PairFull U)} {b : B}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {f : Ω → U}
    (hm : Measurable (pack X Y u v f)) (he : P.map (pack X Y u v f) = K b)
    (t : ℝ≥0) : P.map (fun ω => (X t ω,Y t ω)) = (K.map (atPair t)) b := by
  rw [Kernel.map_apply _ (atPair_meas t),← he]
  exact (Measure.map_map (atPair_meas t) hm).symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {γ : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem paired_white_restart (t : ℝ≥0) (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ ν Y v) :
    let τ := fun _ : Ω => t
    let hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const F t
    let L := Mark.see (F t)
    let V := Shift.randomWhite W hτ
    let u₀ := Shift.density τ u
    let v₀ := Shift.density τ v
    ∃ K : Kernel (Mark.View (F t)) (PairFull AllWhite), IsMarkovKernel K ∧
      HasCondDistrib (pack (Shift.path τ X) (Shift.path τ Y) u₀ v₀ (allWhite V)) L K P ∧
      (∀ q : ℝ≥0, HasCondDistrib (fun ω => (X (t+q) ω,Y (t+q) ω)) L (K.map (atPair q)) P) ∧
      ∀ᵐ ω ∂P, let R := duoLaw (whiteDuo V u₀ v₀) L P (L ω);
        ∃ (U : WhiteNoise (law₂ R) (filt₂ R)) (X' Y' : Paths.Process (Samples₂ R)),
          Shift.WhiteStart U γ (fun _ => X t ω) X' (leftField R) ∧
          Shift.WhiteStart U γ (fun _ => Y t ω) Y' (rightField R) ∧
          (law₂ R).map (pack X' Y' (leftField R) (rightField R) (allWhite U)) = K (L ω) ∧
          ∀ q : ℝ≥0, (law₂ R).map (fun z => (X' q z,Y' q z)) = (K.map (atPair q)) (L ω) := by
  let τ := fun _ : Ω => t
  let hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const F t
  let L := Mark.see (F t)
  let x : Mark.View (F t) → FiniteMeasure ℝ := fun ω => X t ω
  let y : Mark.View (F t) → FiniteMeasure ℝ := fun ω => Y t ω
  have mx : Measurable x := fun _ hs => hx.paths.adapted t hs
  have my : Measurable y := fun _ hs => hy.paths.adapted t hs
  have hL : Measurable[Shift.filtration hτ 0] L := by
    have le : F t ≤ Shift.filtration hτ 0 := by
      rw [Shift.zero]
      exact (IsStoppingTime.measurableSpace_const F t).ge
    exact Mark.see_meas le
  have hL' : Measurable L := Mark.see_meas (F.le _)
  obtain ⟨K,hK,hc,hr⟩ := white_pair_full (F:=Shift.filtration hτ) hL mx my
    ((Shift.white_of_solution hx).restart hτ) ((Shift.white_of_solution hy).restart hτ)
  letI : IsMarkovKernel K := hK
  refine ⟨K,hK,hc,fun q => hc.comp_left (atPair_meas q),?_⟩
  filter_upwards [ae_of_ae_map hL'.aemeasurable hr] with ω hω
  obtain ⟨U,X',Y',a,b,e⟩ := hω
  exact ⟨U,X',Y',a,b,e,atPair_map
    ((meas_full a.1.paths (white_local a.1) (meas_allWhite U)).prodMk
      (meas_full b.1.paths (white_local b.1) (meas_allWhite U))) e⟩

theorem paired_jump_restart (t : ℝ≥0) (hx : Stable.LocalSolution D γ μ X u)
    (hy : Stable.LocalSolution D γ ν Y v) :
    let τ := fun _ : Ω => t
    let hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const F t
    let L := Mark.see (F t)
    let V := Shift.randomPRM D hτ
    let u₀ := Shift.density τ u
    let v₀ := Shift.density τ v
    ∃ K : Kernel (Mark.View (F t)) (PairFull (AllMarks α)), IsMarkovKernel K ∧
      HasCondDistrib (pack (Shift.path τ X) (Shift.path τ Y) u₀ v₀ (allMarks V)) L K P ∧
      (∀ q : ℝ≥0, HasCondDistrib (fun ω => (X (t+q) ω,Y (t+q) ω)) L (K.map (atPair q)) P) ∧
      ∀ᵐ ω ∂P, let R := fibre₂ V u₀ v₀ L (L ω);
        ∃ (U : Stable.MarkedPRM α (extended₂ R) (joined₂ R (Shift.filtration hτ))) (X' Y' : Paths.Process (Extension₂ R)),
          U.N = V.N ∘ outcome₂ R ∧ (∀ A, U.count A = V.count A ∘ outcome₂ R) ∧
          Shift.JumpStart U γ (fun _ => X t ω) X' (leftM R) ∧
          Shift.JumpStart U γ (fun _ => Y t ω) Y' (rightM R) ∧
          (extended₂ R).map (pack X' Y' (leftM R) (rightM R) (allMarks U)) = K (L ω) ∧
          ∀ q : ℝ≥0, (extended₂ R).map (fun z => (X' q z,Y' q z)) = (K.map (atPair q)) (L ω) := by
  let τ := fun _ : Ω => t
  let hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const F t
  let L := Mark.see (F t)
  let x : Mark.View (F t) → FiniteMeasure ℝ := fun ω => X t ω
  let y : Mark.View (F t) → FiniteMeasure ℝ := fun ω => Y t ω
  have mx : Measurable x := fun _ hs => hx.paths.adapted t hs
  have my : Measurable y := fun _ hs => hy.paths.adapted t hs
  have hL : Measurable[Shift.filtration hτ 0] L := by
    have le : F t ≤ Shift.filtration hτ 0 := by
      rw [Shift.zero]
      exact (IsStoppingTime.measurableSpace_const F t).ge
    exact Mark.see_meas le
  have hL' : Measurable L := Mark.see_meas (F.le _)
  obtain ⟨K,hK,hc,hr⟩ := jump_pair_full (F:=Shift.filtration hτ) hL mx my
    ((Shift.jump_of_solution hx).restart hτ) ((Shift.jump_of_solution hy).restart hτ)
  letI : IsMarkovKernel K := hK
  refine ⟨K,hK,hc,fun q => hc.comp_left (atPair_meas q),?_⟩
  filter_upwards [ae_of_ae_map hL'.aemeasurable hr] with ω hω
  obtain ⟨U,X',Y',hn,hd,a,b,e⟩ := hω
  exact ⟨U,X',Y',hn,hd,a,b,e,atPair_map
    ((meas_full a.1.paths (jump_local a.1) (meas_allMarks U)).prodMk
      (meas_full b.1.paths (jump_local b.1) (meas_allMarks U))) e⟩

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.atPair_meas
#print axioms SHEUnified.Group11.Fibre.DF5.atPair_meas
#check @SHEUnified.Group11.Fibre.DF5.atPair_map
#print axioms SHEUnified.Group11.Fibre.DF5.atPair_map
#check @SHEUnified.Group11.Fibre.DF5.paired_white_restart
#print axioms SHEUnified.Group11.Fibre.DF5.paired_white_restart
#check @SHEUnified.Group11.Fibre.DF5.paired_jump_restart
#print axioms SHEUnified.Group11.Fibre.DF5.paired_jump_restart
