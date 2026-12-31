import DS5WhiteCode
import Joint.Reduced

/-! Match the fixed-time backward density to the predictable left density
    over the box. A separate probability-null set for each time is allowed. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified
open DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 2500000

theorem time_ae {p : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), p s) :
    ∀ᵐ t ∂tv, p (NNReal.toReal t) := by
  let S := {s : ℝ | ¬p s}
  have h0 : volume (S ∩ Ioi 0) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioi]
    exact ae_iff.mp h
  let U := toMeasurable volume (S ∩ Ioi 0)
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : MeasurableSet (NNReal.toReal ⁻¹' U) :=
    measurable_coe_nnreal_real (measurableSet_toMeasurable _ _)
  have hz : ((volume : Measure ℝ).comap NNReal.toReal) (NNReal.toReal ⁻¹' U) = 0 := by
    rw [Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image' hs) _ hpre]
    exact measure_mono_null (image_preimage_subset _ _)
      (show volume U = 0 from (measure_toMeasurable _).trans h0)
  rw [ae_iff,tv,Measure.restrict_apply' (show MeasurableSet timeBox from
    measurable_coe_nnreal_real measurableSet_Icc)]
  refine measure_mono_null ?_ hz
  intro s hs
  exact subset_toMeasurable volume (S ∩ Ioi 0) ⟨hs.1,
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hs.2.1⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {u V : Paths.Field Ω} {Y : Paths.Process Ω}
  {g : Ω → FiniteMeasure ℝ} {γ q K : ℝ}

theorem current (ma : Adapted F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) (hl : Paths.RepresentsLeft P Y u) :
    ∀ᵐ t ∂tv, ∀ᵐ ω ∂P, (Y t ω : Measure ℝ) = Paths.densityMeasure (u t ω) := by
  have h := (SHEClosed.Joint.left_iff_current (fun _ => ma.measurable) hc).mp hl
  have k := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  have t := time_ae (p:=fun s => ∀ᵐ ω ∂P,
    (Y s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω)) k
  simpa only [Real.toNNReal_coe] using t

theorem in_slice (hm : Measurable (fld u)) (t : ℝ≥0) (ω : Ω) :
    Measurable (fun x => (u t ω x : ℝ≥0∞)) := by
  have h : Measurable (fun x => fld u (ω,t,x)) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hu : Measurable (u t ω) := by
    simpa only [fld,Real.toNNReal_coe] using h.real_toNNReal
  exact hu.coe_nnreal_ennreal

theorem terminal_identification (ma : Adapted F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) (hl : Paths.RepresentsLeft P Y u)
    (hu : Paths.PredictableField F.predictable u) (hv : Measurable (fld V))
    (density : ∀ t ∈ timeBox, ∀ᵐ ω ∂P, (Y t ω : Measure ℝ) = Paths.densityMeasure (V t ω)) :
    ∀ᵐ p ∂area, ∀ᵐ ω ∂P, fld V (ω,p) = fld u (ω,p) := by
  have h1 := field_meas hu
  have h : ∀ᵐ r ∂tv.prod (P.prod xv),
      fld V (r.2.1,r.1,r.2.2) = fld u (r.2.1,r.1,r.2.2) := by
    have m1 : Measurable (fun r : ℝ≥0 × Ω × ℝ => (r.2.1,r.1,r.2.2)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hv.comp m1) (h1.comp m1))).mpr ?_
    have ht : MeasurableSet timeBox := measurable_coe_nnreal_real measurableSet_Icc
    filter_upwards [current ma hc hl,ae_restrict_mem ht] with t k ht'
    have m2 : Measurable (fun r : Ω × ℝ => (r.1,t,r.2)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hv.comp m2) (h1.comp m2))).mpr ?_
    filter_upwards [k,density t ht'] with ω hω hω'
    have eq := (withDensity_eq_iff_of_sigmaFinite (in_slice hv t ω).aemeasurable (in_slice h1 t ω).aemeasurable).mp
      (hω'.symm.trans hω)
    apply ae_restrict_of_ae
    filter_upwards [eq] with x hx
    exact congrArg NNReal.toReal (ENNReal.coe_injective hx)
  have mp := ((MeasurePreserving.id tv).prod
    (Measure.measurePreserving_swap (μ:=xv) (ν:=P))).comp
    (measurePreserving_prodAssoc tv xv P)
  exact Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae h)

def BackwardReads (P : Measure Ω) (F : Filtration ℝ≥0 m) (g : Ω → FiniteMeasure ℝ)
    (V : Paths.Field Ω) (γ q K : ℝ) : Prop :=
  ∀ t ∈ timeBox, ∀ y ∈ spaceBox, ∃ (H : ℝ≥0 → Ω → ℝ) (Z : Ω → ℝ), Martingale H F P ∧
    H 0 =ᵐ[P] pole g (t,y) ∧ H t =ᵐ[P] (fun ω => (V t ω y : ℝ)) ∧
    (∀ᵐ ω ∂P, |H t ω - H 0 ω| ≤ Z ω) ∧
    Integrable (fun ω => (Z ω)^q) P ∧
    ∀ᵐ ω ∂P, P[(fun x => (Z x)^q) | F 0] ω ≤ K * (1+(H 0 ω)^(q*γ))

theorem bridge_clock (ma : Adapted F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) (hl : Paths.RepresentsLeft P Y u)
    (hu : Paths.PredictableField F.predictable u) (hv : Measurable (fld V))
    (density : ∀ t ∈ timeBox, ∀ᵐ ω ∂P, (Y t ω : Measure ℝ) = Paths.densityMeasure (V t ω))
    (clock : BackwardReads P F g V γ q K) : PoleReads P F g u γ q K := by
  filter_upwards [Mass.inside,terminal_identification ma hc hl hu hv density] with p hp he
  obtain ⟨H,Z,hm,h0,h1,hb⟩ := clock p.1 hp.1 p.2 hp.2
  exact ⟨H,Z,hm,h0,h1.trans he,hb⟩

#print axioms time_ae
#print axioms current
#print axioms terminal_identification
#print axioms bridge_clock
end DS5.Box
