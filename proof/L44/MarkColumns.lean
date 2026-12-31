import L44.Charge

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

include hc in
omit [IsProbabilityMeasure P] in
theorem deposit_meas (hp : PredictableField F u) (ω : Ω) : Measurable (deposit c u ω) := by
  have hmc : Measurable (vecTest c ω) := (vec_meas hc.pred).comp measurable_prodMk_left
  have hmu : Measurable (vecTest u ω) := (vec_meas hp).comp measurable_prodMk_left
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  exact measurable_snd.snd.mul ((hmc.mul hmu).comp hm)

include hu in
theorem impulse_columns (A : Heat) (T : ℝ≥0) (δ M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    rawImpulse D A T U δ M c u ω =
      columns A T ((D.N ω).restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) stamp (deposit c u ω) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hp
  have h : 0 < p.1 := hp.1.1
  change p.2.2 • drive A T c u p.1 ω p.2.1 = _
  rw [drive,ite_eq_left h,smul_smul]
  rfl

include hu hb hc in
theorem impulse_rep (hd : 0 < δ) (M : ℝ) (hp : PredictableField F u) (hs : Square P T univ u)
    (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] slab K T (s,y)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, rawImpulse D A T U δ M c u ω (realPoint z) =
      impulses (D.N ω) K 0 T U δ M c u ω z := by
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  filter_upwards [marks_finite D hu hb T hd M,deposit_mem D hu hb hc hd M hp hs] with ω hw hi
  have hf : IsFiniteMeasure ((D.N ω).restrict (Ioc 0 T ×ˢ U ×ˢ Ioc δ M)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hw⟩
  rw [impulse_columns D hu A T δ M c u ω]
  exact column_formula hm (deposit_meas hc hp ω) hi T hk ha

def ForceRep (K : RowK) (G : Ω → ℝ × ℝ → ℝ) (T : ℝ≥0) (ξ : Law Ω)
    (q : Emission Ω) : Prop :=
  ∀ ω, ∀ᵐ p ∂box T univ, G ω (realPoint p) = initialSource K 0 T ξ q ω p

include hu hb hc in
theorem rawField_of_vector (hd : 0 < δ) (hp : PredictableField F u) (hs : Square P T univ u)
    (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] slab K T (s,y))
    (he : ForceRep K G T ξ q) (h : RawVector D A T U δ M c u G) :
    RawField D K T U δ M c u ξ q := by
  filter_upwards [h,drift_rep hu hb hc a δ hp hs hk ha,
    impulse_rep D hu hb hc hd M hp hs hk ha] with ω heq hdr hj
  filter_upwards [strip_ae heq,he ω,hdr,hj,volume_ae T
    (Lp.coeFn_sub (rawImpulse D A T U δ M c u ω)
      (vectorDrift a T U δ (drive A T c u) ω))] with p hz hf hd' hj' he'
  rw [he',Pi.sub_apply,hf,hd',hj',← add_sub_assoc] at hz
  have time : (p.1 : ℝ).toNNReal = p.1 := by simp
  simpa only [slice,realPoint,time,vecTest,origins] using hz

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.impulse_rep
#print axioms Unified.DotTakeover.L44.rawField_of_vector
