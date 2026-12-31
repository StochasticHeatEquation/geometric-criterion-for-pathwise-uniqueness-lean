import Unified.MildDensity
import Unified.PoissonAvoidance
import Unified.PoissonUnit

/-! Transferring all-time measure order to every original atom. The
left-density convention provides only a product-a.e. identity. The last
step must use predictability and the original Campbell formula. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Paths.Process Ω}
  {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}

theorem null_at_atoms (D : MarkedPRM a P F) {E : Set (Ω × Point)}
    (hp : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))))
    (hz : (P.prod (intensity a)) E = 0) :
    ∀ᵐ ω ∂P, ∀ p, D.N ω {p} ≠ 0 → (ω,p) ∉ E := by
  have he (A : Window a) : ∀ᵐ ω ∂P,
      D.N ω (Prod.mk ω ⁻¹' (E ∩ (univ ×ˢ A.carrier))) = 0 := by
    have h := predictable_window hp A
    have hs : E ∩ (univ ×ˢ A.carrier) ⊆ (univ : Set Ω) ×ˢ A.carrier := inter_subset_right
    exact (lintegral_eq_zero_iff' (D.predictable_count_aemeasurable A hs h)).mp
      ((D.predictable_count_lintegral A hs h).trans (measure_mono_null inter_subset_left hz))
  filter_upwards [ae_all_iff.mpr fun n => he (exhaustion a n)] with ω hw
  intro p hN hn
  obtain ⟨n,h⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by simp)
  have hs : {p} ⊆ Prod.mk ω ⁻¹' (E ∩ (univ ×ˢ (exhaustion a n).carrier)) :=
    singleton_subset_iff.mpr ⟨hn,mem_univ _,h⟩
  exact hN (measure_mono_null hs (hw n))

omit [IsProbabilityMeasure P] in
theorem current_order (hx : Paths.PathData P F a.val μ X u)
    (hy : Paths.PathData P F a.val ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ y ∂volume,
      v s.toNNReal ω y ≤ u s.toNNReal ω y := by
  filter_upwards [hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity,ho] with ω hX hY hu hv hw
  filter_upwards [hu,hv,ae_restrict_of_ae (Mild.current_eq_left hX),
    ae_restrict_of_ae (Mild.current_eq_left hY)] with s hs hs' h₁ h₂
  have h : Paths.densityMeasure (v s.toNNReal ω) ≤ Paths.densityMeasure (u s.toNNReal ω) := by
    rw [← hs, ← hs', ← h₁, ← h₂]
    exact hw _
  have hm : Measurable (fun y => (v s.toNNReal ω y : ℝ≥0∞)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hy.predictable
    exact (hv'.comp (measurable_prodMk_left (x := (s.toNNReal,ω)))).coe_nnreal_ennreal
  have hle : (fun y => (v s.toNNReal ω y : ℝ≥0∞)) ≤ᵐ[volume]
      (fun y => (u s.toNNReal ω y : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun B hB _ => ?_
    simpa only [Paths.densityMeasure,withDensity_apply _ hB] using (h B)
  exact hle.mono fun _ h' => ENNReal.coe_le_coe.mp h'

theorem nnreal_time {R : ℝ≥0 → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), R s.toNNReal) :
    ∀ᵐ s ∂(volume : Measure ℝ).comap NNReal.toReal, R s := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hv : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ici 0), R s.toNNReal := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact h
  rw [← NNReal.range_coe, ← he.map_comap] at hv
  simpa only [Real.toNNReal_coe] using (ae_of_ae_map he.measurable.aemeasurable hv)

def observed (u : Paths.Field Ω) (z : Ω × Point) := (u z.2.1 z.1 z.2.2.1 : ℝ)

theorem observed_pred (hu : Paths.PredictableField F.predictable u) :
    MarkedPredictable F (observed u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact NNReal.continuous_coe.measurable.comp
    (hm.comp (measurable_fst.prodMk measurable_snd.fst))

theorem atom_order (D : MarkedPRM a P F) (hx : Paths.PathData P F a.val μ X u)
    (hy : Paths.PathData P F a.val ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ p, D.N ω {p} ≠ 0 → observed v (ω,p) ≤ observed u (ω,p) := by
  have hu := observed_pred hx.predictable
  have hv := observed_pred hy.predictable
  let E := {z | observed u z < observed v z}
  have hp : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm := measurableSet_lt (show Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
      observed u (p.1.2,p.1.1,p.2)) from hu) hv
    unfold MarkedPredictable
    convert (measurable_const (a := (1:ℝ))).indicator hm using 1
    funext p
    simp only [E, Set.indicator, mem_ofPred_eq]
  have hm := measurableSet_le hv.measurable hu.measurable
  have he : ∀ᵐ z ∂P.prod (intensity a), observed v z ≤ observed u z := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [current_order hx hy ho] with ω hw
    apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm)).mpr
    filter_upwards [nnreal_time (R := fun s => ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw] with s hs
    exact Measure.quasiMeasurePreserving_fst.ae (hs.mono fun _ h => NNReal.coe_le_coe.mpr h)
  have hz := measure_eq_zero_iff_ae_notMem.mpr
    (show ∀ᵐ z ∂P.prod (intensity a), z ∉ E from he.mono fun _ h => h.not_gt)
  exact (null_at_atoms D hp hz).mono fun _ h p hp' => le_of_not_gt (h p hp')

end Unified.Local16
