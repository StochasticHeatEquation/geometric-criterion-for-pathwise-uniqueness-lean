import Unified.DotTakeover.B31.HistoryJointInitial
import Unified.Theory15.UniformOrbit

/-! Project the actual full B31 conditional law to a bounded measurable
one-state observable at any time, including zero. The initial subfield
is arbitrary; its observation comap is precisely the given subfield. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem
  SHEClosed.Joint SHEClosed.Actual SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open SHEUnified.Group11.Fibre SHEUnified.Group11.Fibre.Decode
local notation "FM" => FiniteMeasure ℝ

theorem law_integral_projection {Ω B T : Type*} [MeasurableSpace Ω]
    [mB : MeasurableSpace B] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → B} {Y : Ω → T} (hL : Measurable L) (hY : Measurable Y)
    {K : Kernel B T} [IsMarkovKernel K] (hK : HasCondDistrib Y L K P)
    {f : T → ℝ} (hf : Measurable f) (i : Integrable (fun w => f (Y w)) P) :
    P[fun w => f (Y w) | mB.comap L] =ᵐ[P] fun w => ∫ z, f z ∂K (L w) := by
  let Z := fun w => f (Y w)
  have mZ : Measurable Z := hf.comp hY
  have hc : HasCondDistrib Z L (K.map f) P := hK.comp_left hf
  have eq := (hasCondDistrib_iff_condDistrib_ae_eq hL.aemeasurable mZ.aemeasurable).mp hc
  have e := condExp_ae_eq_integral_condDistrib' (μ := P) hL i
  filter_upwards [e,ae_of_ae_map hL.aemeasurable eq] with w ew qw
  rw [ew,qw,Kernel.map_apply _ hf]
  exact integral_map hf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable

universe v
variable {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {ξ : Ω → FM} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_random_state_projection {W : WhiteNoise P F}
    (hA : A ≤ F 0) (hξ : Measurable[A] ξ) (sol : Shift.WhiteEvolution W γ ξ X u)
    (t : ℝ≥0) {f : FM → ℝ} (hf : Measurable f) (i : Integrable (fun w => f (X t w)) P) :
    P[fun w => f (X t w) | A] =ᵐ[P] fun w => ∫ ν, f ν ∂Shift.whiteKernel.{0} sol.admissible t (ξ w) := by
  obtain ⟨K,hK,hc,hj⟩ := white_initial hA hξ sol
  letI : IsMarkovKernel K := hK
  let y := full X u (allWhite W)
  let g (z : Full AllWhite) := f (z.1 t)
  have mg : Measurable g := hf.comp ((measurable_pi_apply t).comp measurable_fst)
  have my : Measurable y := meas_full sol.paths (white_local sol) (meas_allWhite W)
  have mL : Measurable (Mark.see A) := Mark.see_meas (hA.trans (F.le _))
  have eo := law_integral_projection mL my hc mg i
  rw [Mark.view_comap] at eo
  filter_upwards [eo,hj] with w ew jw
  obtain ⟨V,Y,s,_,law⟩ := jw
  let ν := fibreLaw (whitePair W u) (Mark.see A) P (Mark.see A w)
  have mm : Measurable (full Y (density ν) (allWhite V)) :=
    meas_full s.1.paths (white_local s.1) (meas_allWhite V)
  have e := Shift.white_from_state s t
  change P[fun w => f (X t w) | A] w = _ at ew
  rw [ew,← law,integral_map mm.aemeasurable mg.aestronglyMeasurable]
  change (∫ q, f (Y t q) ∂sampleLaw ν) = _
  rw [← integral_map s.1.paths.adapted.measurable.aemeasurable hf.aestronglyMeasurable,e]

theorem jump_random_state_projection {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hA : A ≤ F 0) (hξ : Measurable[A] ξ) (sol : Shift.JumpEvolution D γ ξ X u)
    (t : ℝ≥0) {f : FM → ℝ} (hf : Measurable f) (i : Integrable (fun w => f (X t w)) P) :
    P[fun w => f (X t w) | A] =ᵐ[P] fun w => ∫ ν, f ν ∂Shift.jumpKernel.{0} (b:=a) sol.admissible t (ξ w) := by
  obtain ⟨K,hK,hc,hj⟩ := jump_initial hA hξ sol
  letI : IsMarkovKernel K := hK
  let y := full X u (allMarks D)
  let g (z : Full (AllMarks a)) := f (z.1 t)
  have mg : Measurable g := hf.comp ((measurable_pi_apply t).comp measurable_fst)
  have my : Measurable y := meas_full sol.paths (jump_local sol) (meas_allMarks D)
  have mL : Measurable (Mark.see A) := Mark.see_meas (hA.trans (F.le _))
  have eo := law_integral_projection mL my hc mg i
  rw [Mark.view_comap] at eo
  filter_upwards [eo,hj] with w ew jw
  obtain ⟨E,Y,_,_,s,_,law⟩ := jw
  let Q := Mark.fibre D u (Mark.see A) (Mark.see A w)
  let v := display (Prod.fst ∘ added Q)
  have mm : Measurable (full Y v (allMarks E)) :=
    meas_full s.1.paths (jump_local s.1) (meas_allMarks E)
  have e := Shift.jump_from_state s t
  change P[fun w => f (X t w) | A] w = _ at ew
  rw [ew,← law,integral_map mm.aemeasurable mg.aestronglyMeasurable]
  change (∫ q, f (Y t q) ∂extended Q) = _
  rw [← integral_map s.1.paths.adapted.measurable.aemeasurable hf.aestronglyMeasurable,e]
  rw [Unified.Theory15.jump_universe (b:=a) sol.admissible]

end Unified.Local18
#print axioms Unified.Local18.white_random_state_projection
#print axioms Unified.Local18.jump_random_state_projection
#check @Unified.Local18.white_random_state_projection
#check @Unified.Local18.jump_random_state_projection
