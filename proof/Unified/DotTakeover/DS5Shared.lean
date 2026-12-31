import Unified.DotTakeover.DS5Noise
import JointTransport.Core

/-! No core or countable-generation hypothesis on the given realization.
    Use the joint path/driver transfer and test the same mass at time two. -/
noncomputable section
universe v w
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified Unified.Couple Unified.Stable SheTheorem
namespace DS5.Detection
set_option maxHeartbeats 500000

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Δ : Type w} [MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {I : Type*} [Countable I] {K : Ω → I → ℝ} {V : Ω → ℝ}
  {J : Δ → I → ℝ} {T : Δ → ℝ}

theorem transported (mv : Measurable V) (mk : Measurable K)
    (mt : Measurable T) (mj : Measurable J)
    (eq : P.map (fun x => (arctan (V x),K x)) = Q.map (fun x => (arctan (T x),J x)))
    (gap : TestGap P V K) : TestGap Q T J := by
  obtain ⟨c,hc,h⟩ := gap
  refine ⟨c,hc,fun D => (h D).trans_eq ?_⟩
  let G := fun p : ℝ × (I → ℝ) => |p.1-D (encode p.2)|^2
  have hm : Measurable G :=
    ((continuous_fst.sub (D.continuous.comp (encode_cont.comp
      continuous_snd))).abs.pow 2).measurable
  have h1 := integral_map ((continuous_arctan.measurable.comp mv).prodMk mk).aemeasurable
    (hm.aestronglyMeasurable (μ:=P.map (fun x => (arctan (V x),K x))))
  have h2 := integral_map ((continuous_arctan.measurable.comp mt).prodMk mj).aemeasurable
    (hm.aestronglyMeasurable (μ:=Q.map (fun x => (arctan (T x),J x))))
  exact (h1.symm.trans (congrArg (fun R => ∫ x, G x ∂R) eq)).trans h2

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}

theorem mass_meas (hz : Adapted F Z) : Measurable (massTwo Z) :=
  Clock.measurable_mass.comp ((hz 2).mono (F.le 2) le_rfl)

theorem white_shared (h : Gaussian.Solution W γ μ Z u)
    (gap : TestGap P (massTwo Z) (whiteCode W)) :
    detected P (whiteInput W) Z ∧ WhiteSeparation.{w} γ μ ∧
      ¬ Gaussian.PathwiseUnique.{w} γ μ := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,V,A,x,hco,k,he⟩ := JointTransport.transfer_core_mass_white.{w} h
  have gap' := transported (mass_meas h.paths.adapted) (measurable_whiteCode W)
    (mass_meas k.paths.adapted) (measurable_whiteCode V) he gap
  exact ⟨detect_white h gap,separate_white hco k gap'⟩

theorem jump_shared (h : LocalSolution D γ μ Z u)
    (gap : TestGap P (massTwo Z) (jumpCode D)) :
    detected P (augment P (allCounts D)) Z ∧ JumpSeparation.{w} a γ μ ∧
      ¬ JumpPathwiseUnique.{w} a γ μ := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,J,A,x,hco,k,he⟩ := JointTransport.transfer_core_mass_mark.{w} h
  have gap' := transported (mass_meas h.paths.adapted) (measurable_jumpCode D)
    (mass_meas k.paths.adapted) (measurable_jumpCode J) he gap
  exact ⟨detect_all_counts h gap,separate_jump hco k gap'⟩

#print axioms transported
#print axioms white_shared
#print axioms jump_shared
end DS5.Detection
