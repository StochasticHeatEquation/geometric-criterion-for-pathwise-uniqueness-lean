import CoarseExact.EventIntegral

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a b C s v A : ℝ} {p z g : ℝ → Ω → ℝ}
  {M : ℝ≥0 → Ω → ℝ}
set_option maxHeartbeats 1600000

def compensatedValue (b : ℝ) (z g : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) :=
  z s ω - primitive b g s ω

theorem Rate.compensated_event (h : Rate F a b C p) (hm : Martingale M F P)
    (hz : ∀ v ∈ Icc a b, ∀ᵐ ω ∂P,
      z v ω = Real.exp (primitive b p v ω) * M (clock b v) ω)
    (hg : ∀ v ω, g v ω = z v ω * p v ω)
    (hi : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc a b)).prod P))
    (hstate : ∀ v ∈ Icc a b, Integrable (z v) P)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hts : t ≤ s)
    {G : Set Ω} (hG : MeasurableSet[F (clock b s)] G) :
    (∫ ω in G, compensatedValue b z g t ω ∂P) =
      ∫ ω in G, compensatedValue b z g s ω ∂P := by
  have hsub : Ioc t s ⊆ Ioc a b := fun _ hx => ⟨ht.1.trans_lt hx.1,hx.2.trans hs.2⟩
  have hsubt : Ioc t b ⊆ Ioc a b := Ioc_subset_Ioc_left ht.1
  have hsubs : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc_left hs.1
  have hIt : Integrable (primitive b g t) P := (hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hsubt le_rfl) le_rfl)).integral_prod_right
  have hIs : Integrable (primitive b g s) P := (hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hsubs le_rfl) le_rfl)).integral_prod_right
  have hIts : Integrable (fun ω => ∫ v in Ioc t s, g v ω) P := (hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)).integral_prod_right
  have he : ∀ᵐ ω ∂P.restrict G, primitive b g t ω =
      (∫ v in Ioc t s, g v ω) + primitive b g s ω := by
    filter_upwards [ae_restrict_of_ae hi.prod_left_ae] with ω hw
    have hd : Disjoint (Ioc t s) (Ioc s b) := by
      rw [Set.disjoint_left]
      exact fun _ hx hy => hy.1.not_ge hx.2
    have hw' : IntegrableOn (fun v : ℝ => g v ω) (Ioc a b) := hw
    unfold primitive
    rw [← Ioc_union_Ioc_eq_Ioc hts hs.2,
       setIntegral_union hd measurableSet_Ioc (hw'.mono_set hsub) (hw'.mono_set hsubs)]
  have hp : (∫ ω in G, primitive b g t ω ∂P) =
      (∫ ω in G, (∫ v in Ioc t s, g v ω) ∂P) + (∫ ω in G, primitive b g s ω ∂P) := by
    rw [integral_congr_ae he,integral_add hIts.integrableOn hIs.integrableOn]
  unfold compensatedValue
  rw [integral_sub (hstate t ht).integrableOn hIt.integrableOn,
    integral_sub (hstate s hs).integrableOn hIs.integrableOn,
    h.event_increment hm hz hg hi ht hs hts hG,hp]
  ring

/-- Actual compensated process, extended constantly beyond the deterministic
horizon. The martingale is one process, not an unrelated centered variable
at each deterministic time. -/
theorem Rate.compensated_martingale (h : Rate F a b C p) (hm : Martingale M F P)
    (hab : a ≤ b)
    (hz : ∀ v ∈ Icc a b, ∀ᵐ ω ∂P,
      z v ω = Real.exp (primitive b p v ω) * M (clock b v) ω)
    (hg : ∀ v ω, g v ω = z v ω * p v ω)
    (hi : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc a b)).prod P))
    (hstate : ∀ v ∈ Icc a b, Integrable (z v) P)
    (hza : ∀ s ∈ Icc a b, Measurable[F (clock b s)] (z s))
    (hga : ∀ s ∈ Icc a b, Measurable[F (clock b s)] (primitive b g s)) :
    Martingale (fun t : ℝ≥0 => compensatedValue b z g (b-min t (b-a).toNNReal)) F P := by
  let T := (b-a).toNNReal
  let f := fun t : ℝ≥0 => compensatedValue b z g (b-min t T)
  have hT : (T:ℝ) = b-a := Real.coe_toNNReal _ (sub_nonneg.mpr hab)
  have hs (t : ℝ≥0) : b-((min t T : ℝ≥0):ℝ) ∈ Icc a b := by
    have ht : ((min t T : ℝ≥0):ℝ) ≤ (T:ℝ) := NNReal.coe_le_coe.mpr (min_le_right ..)
    rw [hT] at ht
    exact ⟨by linarith,sub_le_self _ (NNReal.coe_nonneg _)⟩
  have hc (t : ℝ≥0) : clock b (b-((min t T : ℝ≥0):ℝ)) = min t T := by
    simp only [clock,sub_sub_cancel,Real.toNNReal_coe]
  have hfm (t : ℝ≥0) : Measurable[F t] (f t) := by
    have hm := (hza _ (hs t)).sub (hga _ (hs t))
    rw [hc] at hm
    exact hm.mono (F.mono (min_le_left ..)) le_rfl
  have hint (t : ℝ≥0) : Integrable (f t) P := by
    have hsub : Ioc (b-((min t T : ℝ≥0):ℝ)) b ⊆ Ioc a b := Ioc_subset_Ioc_left (hs t).1
    have hp := (hi.mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)).integral_prod_right
    exact (hstate _ (hs t)).sub hp
  refine ⟨fun t => (hfm t).stronglyMeasurable,?_⟩
  intro u v huv
  apply (ae_eq_condExp_of_forall_setIntegral_eq (F.le u) (hint v)
    (fun G hG hfin => (hint u).integrableOn) ?_
    (hfm u).stronglyMeasurable.aestronglyMeasurable).symm
  intro G hG hfin
  by_cases hu : u ≤ T
  · have hG' : MeasurableSet[F (clock b (b-((min u T : ℝ≥0):ℝ)))] G := by
      rw [hc,min_eq_left hu]
      exact hG
    exact (h.compensated_event hm hz hg hi hstate (hs v) (hs u)
      (sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_min_right T huv)) b) hG').symm
  · have hu' : T ≤ u := le_of_not_ge hu
    have hv' := hu'.trans huv
    have he : f u = f v := by
      dsimp only [f]
      rw [min_eq_right hu',min_eq_right hv']
    change (∫ ω in G, f u ω ∂P) = ∫ ω in G, f v ω ∂P
    rw [he]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.Rate.compensated_event
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.Rate.compensated_martingale
