import DF5R4Delay
import DF5R3Restart

/-! Positive-rational formulation with an explicit conditional distribution.
Extinction at the cut is allowed. The jump restart additionally retains the
same counts as in paired_jump_restart. -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
local instance : PolishSpace (FiniteMeasure ℝ) := Stamp.state_polish
open Decode Lifting

universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {h l : ℝ}

variable {γ : ℝ} {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem identify_rational {U : Type*} [MeasurableSpace U]
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v) (t : ℝ≥0)
    {K : Kernel (Mark.View (F t)) (PairFull U)} [IsMarkovKernel K]
    (hc : ∀ q : ℝ≥0, HasCondDistrib (stateAt X Y (t+q)) (Mark.see (F t)) (K.map (atPair q)) P) :
    ∀ᵐ ω ∂P, ∀ q : ℚ, (K.map (atPair (qtime q))) (Mark.see (F t) ω) =
      lawAfter P F t X Y (qtime q) ω := by
  have hm := Mark.see_meas (F.le t)
  apply ae_all_iff.mpr
  intro q
  have hz : Measurable (stateAt X Y (t+qtime q)) :=
    ((px.adapted _).mono (F.le _) le_rfl).prodMk ((py.adapted _).mono (F.le _) le_rfl)
  have hq := (hasCondDistrib_iff_condDistrib_ae_eq hm.aemeasurable
    hz.aemeasurable).mp (hc (qtime q))
  exact ae_of_ae_map hm.aemeasurable hq.symm

theorem white_rational_start (t : ℝ≥0) (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ ν Y v) :
    ∀ᵐ ω ∂P, ∃ (S : Type) (mS : MeasurableSpace S) (Q : Measure S) (_iQ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 mS) (_rc : G.IsRightContinuous) (_cp : G.IsComplete Q)
      (U : WhiteNoise Q G) (X' Y' : Paths.Process S) (u' v' : Paths.Field S),
      Shift.WhiteStart U γ (fun _ => X t ω) X' u' ∧
      Shift.WhiteStart U γ (fun _ => Y t ω) Y' v' ∧
      ∀ q : ℚ, 0 < q → Q.map (stateAt X' Y' (qtime q)) = lawAfter P F t X Y (qtime q) ω := by
  obtain ⟨K,hK,_,hc,h⟩ := paired_white_restart t hx hy
  letI : IsMarkovKernel K := hK
  filter_upwards [h,identify_rational hx.paths hy.paths t (K:=K) hc] with ω he eq
  obtain ⟨U,X',Y',p,q,_,e⟩ := he
  exact ⟨_,_,_,inferInstance,_,inferInstance,inferInstance,U,X',Y',_,_,p,q,fun r _ =>
    (e _).trans (eq r)⟩

theorem jump_rational_start (t : ℝ≥0) (hx : Stable.LocalSolution D γ μ X u)
    (hy : Stable.LocalSolution D γ ν Y v) :
    ∀ᵐ ω ∂P, ∃ (S : Type w) (mS : MeasurableSpace S) (Q : Measure S) (_iQ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 mS) (_rc : G.IsRightContinuous) (_cp : G.IsComplete Q)
      (U : Stable.MarkedPRM a Q G) (X' Y' : Paths.Process S) (u' v' : Paths.Field S),
      Shift.JumpStart U γ (fun _ => X t ω) X' u' ∧
      Shift.JumpStart U γ (fun _ => Y t ω) Y' v' ∧
      ∀ q : ℚ, 0 < q → Q.map (stateAt X' Y' (qtime q)) = lawAfter P F t X Y (qtime q) ω := by
  obtain ⟨K,hK,_,hc,h⟩ := paired_jump_restart t hx hy
  letI : IsMarkovKernel K := hK
  filter_upwards [h,identify_rational hx.paths hy.paths t (K:=K) hc] with ω he eq
  obtain ⟨U,X',Y',_,_,p,q,_,e⟩ := he
  exact ⟨_,_,_,inferInstance,_,inferInstance,inferInstance,U,X',Y',_,_,p,q,fun r _ =>
    (e _).trans (eq r)⟩

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.identify_rational
#print axioms SHEUnified.Group11.Fibre.DF5.identify_rational
#check @SHEUnified.Group11.Fibre.DF5.white_rational_start
#print axioms SHEUnified.Group11.Fibre.DF5.white_rational_start
#check @SHEUnified.Group11.Fibre.DF5.jump_rational_start
#print axioms SHEUnified.Group11.Fibre.DF5.jump_rational_start
