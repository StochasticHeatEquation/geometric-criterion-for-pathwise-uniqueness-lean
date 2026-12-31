import Unified.DotTakeover.ClosedWindowPhysical
import DotRegularizationLimit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology G23.Coefficient.Parameters
namespace Unified.DotTakeover.ClosedWindow
open Strong (Fixed)
open G23.JointLaw (Space Joint WhiteData MarkedData WhiteLaw MarkedLaw law whiteRecord white_meas)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Group17.StableArray (fullArray fullArray_meas_filtered)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] DotIntegrals.Regularization.ambient_polish
local instance ambientMeas (m : ℕ) : MeasurableSpace (DotIntegrals.Regularization.Ambient m) := borel _
local instance ambientBorel (m : ℕ) : BorelSpace (DotIntegrals.Regularization.Ambient m) := ⟨rfl⟩
set_option maxHeartbeats 1400000
theorem white_terminal_limit_original {γ : ℝ} (ha : RootAux.Admissible 2 γ)
    {v : ℝ≥0} (hv : 0<v) : WhiteTerminalLimit γ v := by
  intro b hξ μn μ hμ Q hQ
  have hRep (n : ℕ) := (hQ n).2
  choose S W X u hEq hLaw using hRep
  let r : ℕ → DotIntegrals.Regularization.Family.{0} 1 := fun n =>
    { S := S n
      Y := fun _ => X n
      v := fun _ => u n }
  let ν := fun n (_ : Fin 1) => μn n
  let μ0 := fun _ : Fin 1 => μ
  have reg : (DotIntegrals.Regularization.config ha).Regime (fun n => (b n).scheme) .power := by
    refine .exhausting (fun n => (b n).ξ) (fun n => (b n).pos) (fun n => (b n).A)
      (fun n => (b n).interval) (fun n => (b n).bounded) (fun n => (b n).full) hξ ?_
    intro R hR
    exact Eventually.of_forall fun n => by rw [(b n).full rfl]; exact subset_univ _
  obtain ⟨_,hExt⟩ := DotIntegrals.Regularization.regularization_limit_white (r:=r) (ν:=ν) (μ:=μ0)
    ha reg (fun _ => hμ) W (fun n _ => hEq n)
  obtain ⟨φ,S0,W0,u0,Z0,hφ,hEq0,_,hSlices⟩ := hExt id strictMono_id
  let L := S0.P.toProbabilityMeasure.map (Z0 0 v)
  have hs0 : WhitePath W0 .power γ μ (Z0 0) (u0 0) :=
    ⟨⟨ha.power,ha.sub⟩,(hEq0 0).choose,(hEq0 0).choose_spec⟩
  refine ⟨φ,L,hφ,⟨S0,W0,Z0 0,u0 0,hs0,rfl⟩,?_⟩
  have hSlice := hSlices 1 (fun _ => 0) (fun _ => v) (fun _ => hv)
  have hCont : Continuous (fun z : DotIntegrals.Regularization.Ambient 1×(Fin 1→State) => z.2 0) :=
    (continuous_apply (0:Fin 1)).comp continuous_snd
  have hm := hSlice.continuous_comp hCont
  change TendstoInDistribution (fun i => X (φ i) v) atTop (Z0 0 v)
    (fun i => (S (φ i)).P) S0.P at hm
  have ht := hm.tendsto
  simp only [Measure.toProbabilityMeasure_map] at ht
  have hterm (i : ℕ) : terminal v (Q (φ i)) = (S (φ i)).P.toProbabilityMeasure.map (X (φ i) v) := by
    rw [hLaw]
    exact terminal_original (hEq (φ i)).choose (white_meas (W (φ i))) v
  exact ht.congr' (Eventually.of_forall fun i => (hterm i).symm)

theorem marked_terminal_limit_original (δ : Stable.Index) {γ : ℝ} (ha : RootAux.Admissible δ.val γ)
    {v : ℝ≥0} (hv : 0<v) : MarkedTerminalLimit δ γ v := by
  intro b hξ hInt μn μ hμ Q hQ
  have hRep (n : ℕ) := (hQ n).2
  choose S W X u hEq hLaw using hRep
  let r : ℕ → DotIntegrals.Regularization.Family.{0} 1 := fun n =>
    { S := S n
      Y := fun _ => X n
      v := fun _ => u n }
  let ν := fun n (_ : Fin 1) => μn n
  let μ0 := fun _ : Fin 1 => μ
  have reg : (DotIntegrals.Regularization.config ha).Regime (fun n => (b n).scheme) .power := by
    refine .exhausting (fun n => (b n).ξ) (fun n => (b n).pos) (fun n => (b n).A)
      (fun n => (b n).interval) (fun n => (b n).bounded) (fun n => (b n).full) hξ ?_
    intro R hR
    exact hInt (-R) R
  obtain ⟨_,hExt⟩ := DotIntegrals.Regularization.regularization_limit_jump (r:=r) (ν:=ν) (μ:=μ0)
    ha reg (fun _ => hμ) W (fun n _ => hEq n)
  obtain ⟨φ,S0,W0,u0,Z0,hφ,hEq0,_,hSlices⟩ := hExt id strictMono_id
  let L := S0.P.toProbabilityMeasure.map (Z0 0 v)
  have hs0 : MarkedPath W0 .power γ μ (Z0 0) (u0 0) :=
    ⟨⟨ha.power,ha.sub⟩,(hEq0 0).choose,(hEq0 0).choose_spec⟩
  refine ⟨φ,L,hφ,⟨S0,W0,Z0 0,u0 0,hs0,rfl⟩,?_⟩
  have hSlice := hSlices 1 (fun _ => 0) (fun _ => v) (fun _ => hv)
  have hCont : Continuous (fun z : DotIntegrals.Regularization.Ambient 1×(Fin 1→State) => z.2 0) :=
    (continuous_apply (0:Fin 1)).comp continuous_snd
  have hm := hSlice.continuous_comp hCont
  change TendstoInDistribution (fun i => X (φ i) v) atTop (Z0 0 v)
    (fun i => (S (φ i)).P) S0.P at hm
  have ht := hm.tendsto
  simp only [Measure.toProbabilityMeasure_map] at ht
  have hterm (i : ℕ) : terminal v (Q (φ i)) = (S (φ i)).P.toProbabilityMeasure.map (X (φ i) v) := by
    rw [hLaw]
    exact terminal_original (hEq (φ i)).choose (fullArray_meas_filtered (W (φ i)) .all) v
  exact ht.congr' (Eventually.of_forall fun i => (hterm i).symm)

end Unified.DotTakeover.ClosedWindow
#print axioms Unified.DotTakeover.ClosedWindow.white_terminal_limit_original
#print axioms Unified.DotTakeover.ClosedWindow.marked_terminal_limit_original

