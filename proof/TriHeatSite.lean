import TriHeatWeighted

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

theorem strip_time (S : ℝ≥0) :
    ∀ᵐ z ∂Clock.spaceTime S, (0:ℝ) < z.1 ∧ z.1 ≤ (S:ℝ) :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

/-- Quotient by the predictable law, so the limit of the fixed point iteration
has a genuinely predictable representative. -/
def Site (_F : Filtration ℝ≥0 m) := (ℝ≥0 × Ω) × ℝ

instance siteMeas (F : Filtration ℝ≥0 m) : MeasurableSpace (Site F) :=
  F.predictable.prod inferInstance

def sendSite (F : Filtration ℝ≥0 m) (z : Ω × (ℝ × ℝ)) : Site F :=
  ((z.2.1.toNNReal,z.1),z.2.2)

theorem sendSite_meas (F : Filtration ℝ≥0 m) : Measurable (sendSite F) :=
  (((measurable_snd.fst.real_toNNReal.prodMk measurable_fst).mono le_rfl
    (SheTheorem.predictable_le_ambient F)).prodMk measurable_snd.snd)

def siteLaw (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : ℝ≥0) : Measure (Site F) :=
  (P.prod (Clock.spaceTime S)).map (sendSite F)

abbrev Hilb (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : ℝ≥0) :=
  Lp ℝ 2 (siteLaw P F S)

def weightMap (F : Filtration ℝ≥0 m) (η : ℝ) (f : ScalarField Ω) : Site F → ℝ :=
  fun z => w (η/2) (z.1.1,z.2) * f z.1.1 z.1.2 z.2

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem weightMap_meas (hf : PredictableField F f) (η : ℝ) :
    Measurable (weightMap F η f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=F)).comp measurable_fst)
  exact ((wm _).comp (ht.prodMk measurable_snd)).mul hf

def unweight (η : ℝ) (x : Hilb P F S) : ScalarField Ω :=
  fun t ω y => x ((t,ω),y) / w (η/2) (t,y)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_unweight (η : ℝ) (x : Hilb P F S) :
    PredictableField F (unweight η x) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=F)).comp measurable_fst)
  exact (Lp.stronglyMeasurable x).measurable.div ((wm _).comp (ht.prodMk measurable_snd))

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem weight_unweight (η : ℝ) (x : Hilb P F S) :
    weightMap F η (unweight η x) = (x : Site F → ℝ) := by
  funext z
  exact mul_div_cancel₀ _ (wp (η/2) ((z.1.1:ℝ),z.2)).ne'

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem weighted_norm (hf : PredictableField F f) :
    normη P S η f = eLpNorm (weightMap F η f) 2 (siteLaw P F S) := by
  rw [norm_eq hf,siteLaw,eLpNorm_map_measure
    (weightMap_meas hf _).aestronglyMeasurable (sendSite_meas F).aemeasurable]
  apply eLpNorm_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=P)).ae (strip_time S)] with p hp
  simp only [Function.comp_apply,scaled,slice,weightMap,sendSite,Real.coe_toNNReal _ hp.1.le]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem unweight_ok (η : ℝ) (x : Hilb P F S) : Weighted P F S η (unweight η x) := by
  refine ⟨pred_unweight η x,?_⟩
  rw [weighted_norm (pred_unweight η x),weight_unweight]
  exact (Lp.memLp x).eLpNorm_lt_top.ne

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Weighted.mem (hf : Weighted P F S η f) :
    MemLp (weightMap F η f) 2 (siteLaw P F S) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (by
    rw [← weighted_norm hf.1]
    exact lt_top_iff_ne_top.mpr hf.2)

def pack (hf : Weighted P F S η f) : Hilb P F S := hf.mem.toLp _

theorem weight_sub (F : Filtration ℝ≥0 m) (η : ℝ) (f g : ScalarField Ω) :
    weightMap F η (f-g) = weightMap F η f - weightMap F η g := by
  funext z
  simp only [weightMap,Pi.sub_apply,mul_sub]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem pack_dist (hf : Weighted P F S η f) (hg : Weighted P F S η g) :
    edist (pack hf) (pack hg) = normη P S η (f-g) := by
  rw [Lp.edist_def,weighted_norm (pred_sub hf.1 hg.1),weight_sub]
  exact eLpNorm_congr_ae (hf.mem.coeFn_toLp.sub hg.mem.coeFn_toLp)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem unpack_dist (η : ℝ) (x y : Hilb P F S) :
    normη P S η (unweight η x - unweight η y) = edist x y := by
  rw [Lp.edist_def,weighted_norm (pred_sub (pred_unweight η x)
    (pred_unweight η y)),weight_sub,weight_unweight,weight_unweight]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem unpack_pack (hf : Weighted P F S η f) :
    ∀ᵐ ω ∂P, slice (unweight η (pack hf)) ω =ᵐ[Clock.spaceTime S] slice f ω := by
  have : SFinite (Clock.spaceTime S) := by unfold Clock.spaceTime; infer_instance
  have he : ∀ᵐ p ∂P.prod (Clock.spaceTime S),
      weightMap F η (unweight η (pack hf)) (sendSite F p) = weightMap F η f (sendSite F p) := by
    rw [weight_unweight]
    exact ae_of_ae_map (sendSite_meas F).aemeasurable hf.mem.coeFn_toLp
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hw
  filter_upwards [hw] with z hz
  exact mul_left_cancel₀ (wp _ _).ne' hz

end SHEUnified.TriHeat
end
