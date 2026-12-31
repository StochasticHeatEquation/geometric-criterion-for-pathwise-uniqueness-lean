import Unified.Theory09.BandProduct

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {σ : Ω → WithTop ℝ≥0} {g f : Ω × Point → ℝ}

variable {T : ℝ≥0}

def bandJump (D : MarkedPRM a P F) (f g : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p, f (ω,p) * g (ω,p) ∂D.N ω

theorem band_drift_integrable (hf : SimpleWindow a F f) (hg : SimpleWindow a F g) :
    Integrable (bandDrift a f g) P ∧
    (∫ ω, bandDrift a f g ω ∂P) = ∫ z, f z * g z ∂P.prod (intensity a) := by
  have hi : Integrable (fun z => f z * g z) (P.prod (intensity a)) :=
    hf.square.integrable_mul hg.square
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

theorem band_jump_split (D : MarkedPRM a P F) (hft : cutOffAt T f) (g : Ω × Point → ℝ)
    (ω : Ω) : bandJump D f g ω =
      D.value (fun p => f p * g p) T ω + bandDrift a f g ω := by
  have hp : cutOffAt T (fun p => f p * g p) := by
    intro ω p h
    simp only [hft ω p h,zero_mul]
  rw [MarkedPRM.value,← total_eq_value_aux a _ hp ω,compensatedTotal,bandJump,bandDrift]
  ring

theorem band_jump_mean (D : MarkedPRM a P F) (hf : SimpleWindow a F f)
    (hg : SimpleWindow a F g) (hft : cutOffAt T f) :
    Integrable (bandJump D f g) P ∧
    (∫ ω, bandJump D f g ω ∂P) = ∫ ω, bandDrift a f g ω ∂P := by
  obtain ⟨hi,hz⟩ := window_mean D (band_mul hf hg) T
  have hj := (band_drift_integrable (P := P) hf hg).1
  rw [show bandJump D f g = fun ω => D.value (fun p => f p * g p) T ω + bandDrift a f g ω
    from funext (band_jump_split D hft g)]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,hz,zero_add]

theorem band_cross_drift (D : MarkedPRM a P F) (hf : SimpleWindow a F f)
    (hg : SimpleWindow a F g) (hft : cutOffAt T f) :
    (∫ ω, D.value f T ω * D.value g T ω ∂P) = ∫ ω, bandDrift a f g ω ∂P := by
  rw [(band_cross D hf hg T).2,(band_drift_integrable hf hg).2,
    ← integral_indicator (untilMeas (isStoppingTime_const F T))]
  apply integral_congr_ae
  filter_upwards [positive_time_ae P a] with p hp
  by_cases he : p.2.1 ≤ T
  · exact indicator_of_mem (show p ∈ untilSet (fun _ => (T : WithTop ℝ≥0)) from
      ⟨hp,WithTop.coe_le_coe.mpr he⟩) _
  · simp only [indicator,show f p = 0 from hft _ _ (lt_of_not_ge he),zero_mul,ite_self]

theorem band_left_sum (D : MarkedPRM a P F) (hf : SimpleWindow a F f)
    (hg : SimpleWindow a F g) (hft : cutOffAt T f) (hgt : cutOffAt T g) :
    Integrable (fun ω => bandLeft D f g ω + bandLeft D g f ω) P ∧
    (∫ ω, bandLeft D f g ω + bandLeft D g f ω ∂P) = 0 := by
  have hi := (band_cross D hf hg T).1
  obtain ⟨hj,he⟩ := band_jump_mean D hf hg hft
  have hx : (fun ω => bandLeft D f g ω + bandLeft D g f ω) =ᵐ[P]
      fun ω => D.value f T ω * D.value g T ω - bandJump D f g ω := by
    filter_upwards [band_product D hf hg hft hgt] with ω h
    rw [h,band_jump_split D hft]
    ring
  refine ⟨(hi.sub hj).congr hx.symm,?_⟩
  rw [integral_congr_ae hx,integral_sub hi hj,band_cross_drift D hf hg hft,he,sub_self]

end Unified.Theory09
