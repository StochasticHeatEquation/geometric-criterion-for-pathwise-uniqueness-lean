import L43.Duhamel

/-! The actual heat columns also provide the predictable forcing process
used by the physical fixed point. The kernel is analytic only to specify
a jointly measurable version of the original killed heat. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 450000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}
open Unified.DotTakeover.L44 (sourceVector sourceVector_rep averaged_pred averaged_eq)
open Unified.Theory10.Window (slab lag)

def column (O : Option (ℝ × ℝ)) (p : ℝ × ℝ) (z : ℝ) := analyticKernel O p.1 p.2 z

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem duration_eq (hO : ValidDomain O) (hq : Density F P T q) (ω : Ω) :
    action hO (plane q ω) = duration (column O) q ω := by
  funext p
  have hm : Measurable (fun z => (analyticRows O hO).kernel p z * plane q ω z) :=
    (((analyticRows O hO).meas.comp
    ((measurable_const (a:=p)).prodMk measurable_id)).mul (plane_meas hq ω))
  unfold action duration
  rw [← real_time_strip,integral_map
    (show Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) from
      Unified.Local20.Cap.embedding.measurable).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  simp only [analyticRows,Prod.map,plane,Real.toNNReal_coe,id_eq,column,lag]
  rw [mul_comm,analyticKernel_symm]

theorem columns (hO : ValidDomain O) (t s : ℝ≥0) (z : ℝ) :
    ⇑((stableHeat O).atom t s z) =ᵐ[volume] slab (column O) t (s,z) :=
  stable_atom_analytic O hO t s z

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem emit (hO : ValidDomain O) (hq : Density F P T q) :
    ∃ w : ScalarField Ω, FieldL2 P F T w ∧
      ∀ᵐ ω ∂P, slice w ω =ᵐ[Clock.spaceTime T] duration (column O) q ω := by
  have hk : Measurable (Function.uncurry (column O)) := analyticKernel_joint O
  obtain ⟨w,hw,he⟩ := averaged_pred hk hq
  refine ⟨w,⟨hw,?_⟩,?_⟩
  · filter_upwards [he,sourceVector_rep (stableHeat O) (column O) hk (columns hO) hq]
      with ω h h'
    exact ((Lp.memLp (sourceVector (stableHeat O) T q ω)).mono_measure
      (Unified.LinearInputs16.time_le T)).ae_eq (h'.trans h.symm)
  filter_upwards [he] with ω h using h.trans (averaged_eq (column O) T q ω)

theorem actual_data (hO : ValidDomain O) (hq : Density F P T q)
    (hs : SquareSource P T q) (hd : Carries P T O q) :
    DensityData P F T hO (rows q) (duration (column O) q) := by
  refine ⟨joint_rows hq,known_rows hq,rows_support hq hs hd,rows_square hq hs,
    version_rows hq hs,?_,?_⟩
  · filter_upwards [plane_mass hq,rows_eq hq hs] with ω hw he
    exact ⟨plane q ω,hw,he⟩
  obtain ⟨w,hw,he⟩ := emit hO hq
  filter_upwards [he,hw.mem,plane_square hs,rows_square hq hs,rows_eq hq hs]
    with ω he' hw' hp hx hf
  refine ⟨(hw'.ae_eq he').aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
  have hl : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs'.2
  have hh := heat_pair hO (plane_meas hq ω) hp hx.1 hx.2 hf hl
    (Real.toNNReal_pos.mpr hs'.1)
  rw [duration_eq hO hq,Real.coe_toNNReal _ hs'.1.le] at hh
  exact hh

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.actual_data
