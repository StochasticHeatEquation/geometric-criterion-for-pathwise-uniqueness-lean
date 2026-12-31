import CoarseExact.EventRate

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a b C s v A : ℝ} {p z g : ℝ → Ω → ℝ}
  {M : ℝ≥0 → Ω → ℝ}
set_option maxHeartbeats 1600000

theorem Rate.event_value (h : Rate F a b C p) (hm : Martingale M F P)
    (hs : s ∈ Icc a b) {G : Set Ω}
    (hz : ∀ᵐ ω ∂P, z s ω = Real.exp (primitive b p s ω) * M (clock b s) ω) :
    (∫ ω in G, z s ω ∂P) =
      (∫ ω in G, M (clock b s) ω ∂P) +
      (∫ v in Ioc s b, ∫ ω in G, slope b p v ω * M (clock b s) ω ∂P) := by
  let t := clock b s
  let u := fun v ω => slope b p v ω * M t ω
  let J := fun ω => ∫ v in Ioc s b, u v ω
  have hsub : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc_left hs.1
  have hu : Integrable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Ioc s b)).prod (P.restrict G)) :=
    (h.aux_int hs (hm.integrable t)).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hj : Integrable J (P.restrict G) := hu.integral_prod_right
  have he : ∀ᵐ ω ∂(P.restrict G), z s ω = M t ω + J ω := by
    filter_upwards [ae_restrict_of_ae hz] with ω hw
    have hcost : ∫ v in Ioc s b, |p v ω| ≤ C :=
      (setIntegral_mono_set (h.full ω).abs (ae_of_all _ fun _ => abs_nonneg _)
        (ae_of_all _ fun _ hv => hsub hv)).trans (h.cost ω)
    have hJ : J ω = (Real.exp (primitive b p s ω)-1) * M t ω := by
      unfold J u slope primitive
      rw [integral_mul_const,signed_exp hs.2 h.nonneg ((h.full ω).mono_set hsub) hcost]
    rw [hw,hJ]
    change Real.exp (primitive b p s ω)*M t ω = M t ω + _
    ring
  rw [integral_congr_ae he,integral_add ((hm.integrable t).mono_measure Measure.restrict_le_self) hj,
    show (∫ ω in G, J ω ∂P) = (∫ v in Ioc s b, ∫ ω in G, u v ω ∂P) from
      (integral_integral_swap hu).symm]

/-- Same stopped exponential, exact backward interval and past event:
the full conditional drift, not merely a centered endpoint remainder. -/
theorem Rate.event_increment (h : Rate F a b C p) (hm : Martingale M F P)
    (hz : ∀ v ∈ Icc a b, ∀ᵐ ω ∂P,
      z v ω = Real.exp (primitive b p v ω) * M (clock b v) ω)
    (hg : ∀ v ω, g v ω = z v ω * p v ω)
    (hi : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc a b)).prod P))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hts : t ≤ s)
    {G : Set Ω} (hG : MeasurableSet[F (clock b s)] G) :
    (∫ ω in G, z t ω ∂P) = (∫ ω in G, z s ω ∂P) +
      ∫ ω in G, (∫ v in Ioc t s, g v ω) ∂P := by
  let u := fun v ω => slope b p v ω * M (clock b t) ω
  let w := fun v ω => slope b p v ω * M (clock b s) ω
  let j := fun v => ∫ ω in G, u v ω ∂P
  let k := fun v => ∫ ω in G, w v ω ∂P
  let l := fun v => ∫ ω in G, g v ω ∂P
  have hu : Integrable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Ioc t b)).prod P) :=
    h.aux_int ht (hm.integrable (clock b t))
  have hw : Integrable (Function.uncurry w)
      (((volume : Measure ℝ).restrict (Ioc s b)).prod P) :=
    h.aux_int hs (hm.integrable (clock b s))
  have hsub : Ioc t s ⊆ Ioc t b := Ioc_subset_Ioc_right hs.2
  have hsub' : Ioc s b ⊆ Ioc t b := Ioc_subset_Ioc_left hts
  have huG := hu.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := G) (μ := P)))
  have hj : IntegrableOn j (Ioc t b) := huG.integral_prod_left
  have hiG : Integrable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Ioc t s)).prod (P.restrict G)) :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (hsub.trans (Ioc_subset_Ioc_left ht.1)) le_rfl) Measure.restrict_le_self)
  have hnew : (∫ v in Ioc t s, j v) = ∫ v in Ioc t s, l v := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub hu.prod_right_ae] with v hv hvint
    have hv' : v ∈ Icc a b := ⟨ht.1.trans hv.1.le,hv.2.trans hs.2⟩
    have hG' : MeasurableSet[F (clock b v)] G :=
      F.mono (Real.toNNReal_mono (sub_le_sub_left hv.2 b)) _ hG
    exact h.event_pair hm hv' hv.1.le hG' hvint (hz v hv') (hg v)
  have hold : (∫ v in Ioc s b, j v) = ∫ v in Ioc s b, k v := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub' hu.prod_right_ae] with v hv hvint
    have hv' : v ∈ Icc a b := ⟨hs.1.trans hv.1.le,hv.2⟩
    exact h.event_old hm hv' hv.1.le hts hG hvint
  have hd : Disjoint (Ioc t s) (Ioc s b) := by
    rw [Set.disjoint_left]
    exact fun _ hv hw => hw.1.not_ge hv.2
  have he : Ioc t s ∪ Ioc s b = Ioc t b := Ioc_union_Ioc_eq_Ioc hts hs.2
  have hspl : (∫ v in Ioc t b, j v) = (∫ v in Ioc t s, l v) + (∫ v in Ioc s b, k v) := by
    rw [← he,setIntegral_union hd measurableSet_Ioc (hj.mono_set hsub) (hj.mono_set hsub'),hnew,hold]
  have hM := hm.setIntegral_eq (Real.toNNReal_mono (sub_le_sub_left hts b)) hG
  change (∫ ω in G, M (clock b s) ω ∂P) = ∫ ω in G, M (clock b t) ω ∂P at hM
  rw [h.event_value hm ht (hz t ht),h.event_value hm hs (hz s hs)]
  change (∫ ω in G, M (clock b t) ω ∂P) + (∫ v in Ioc t b, j v) =
    (∫ ω in G, M (clock b s) ω ∂P) + (∫ v in Ioc s b,k v) + _
  rw [hspl,← integral_integral_swap hiG, hM]
  dsimp only [l]
  ring

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.Rate.event_value
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.Rate.event_increment
