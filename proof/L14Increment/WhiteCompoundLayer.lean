import L14Increment.WhiteCompoundBounded

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment.WhiteCompoundAux
open SHEClosed.Actual SHEClosed.Actual.Tight SHEClosed.Actual.Limit PathSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {k : ℕ}

def planeLift (A : NoiseSet) : Set (ℝ≥0 × ℝ) :=
  {p | ((p.1:ℝ),p.2) ∈ A.carrier}

def clock : Measure ℝ≥0 := (volume : Measure ℝ).comap NNReal.toReal

theorem planeLift_meas (A : NoiseSet) : MeasurableSet (planeLift A) :=
  A.measurable.preimage ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)

theorem planeLift_volume (A : NoiseSet) :
    (clock.prod (volume : Measure ℝ)) (planeLift A) = volume A.carrier := by
  let g := fun t : ℝ => (volume : Measure ℝ) (Prod.mk t ⁻¹' A.carrier)
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hg : (∫⁻ t, g (t:ℝ) ∂clock) = volume A.carrier := by
    rw [clock,← he.lintegral_map g,he.map_comap,NNReal.range_coe,Measure.volume_eq_prod,
      Measure.prod_apply A.measurable]
    change (∫⁻ t in Ici (0:ℝ), g t) = ∫⁻ t, g t
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ici (0:ℝ)
    · rw [indicator_of_mem ht]
    have hz : Prod.mk t ⁻¹' A.carrier = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact ht (A.nonnegTime _ hy)
    rw [indicator_of_notMem ht]
    simp [g,hz]
  rw [Measure.prod_apply (planeLift_meas A)]
  exact hg

def box (A : NoiseSet) (S : Set ℝ) : Set Point :=
  {z | ((z.1:ℝ),z.2.1) ∈ A.carrier ∧ z.2.2 ∈ S}

theorem box_meas (A : NoiseSet) {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (box A S) :=
  (A.measurable.preimage ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
    measurable_snd.fst)).inter (hS.preimage measurable_snd.snd)

theorem box_size (A : NoiseSet) {S : Set ℝ} (hS : MeasurableSet S) :
    intensity a (box A S) = volume A.carrier * marks a S := by
  have hp := measurePreserving_prodAssoc clock (volume : Measure ℝ) (marks a)
  have e := hp.measure_preimage (box_meas A hS).nullMeasurableSet
  change ((clock.prod volume).prod (marks a)) (planeLift A ×ˢ S) =
    intensity a (box A S) at e
  rw [← e,Measure.prod_prod,planeLift_volume]

theorem box_integral (A : NoiseSet) {S : Set ℝ} (hS : MeasurableSet S)
    (g : ℝ → ℂ) :
    (∫ z in box A S, g z.2.2 ∂intensity a) =
      (volume.real A.carrier : ℂ) * ∫ b in S, g b ∂marks a := by
  have hp := measurePreserving_prodAssoc clock (volume : Measure ℝ) (marks a)
  rw [← integral_indicator (box_meas A hS)]
  have e := hp.integral_comp' ((box A S).indicator (fun z : Point => g z.2.2))
  change (∫ z, (box A S).indicator (fun z : Point => g z.2.2) z ∂clock.prod (volume.prod (marks a))) = _
  rw [← e]
  change (∫ z, (planeLift A ×ˢ S).indicator (fun z : (ℝ≥0 × ℝ) × ℝ => g z.2) z
    ∂(clock.prod volume).prod (marks a)) = _
  rw [integral_indicator ((planeLift_meas A).prod hS)]
  let : SigmaFinite clock := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have ex := setIntegral_prod_mul (μ:=clock.prod volume) (ν:=marks a)
    (fun _ => (1:ℂ)) g (planeLift A) S
  simp only [one_mul] at ex
  rw [ex,setIntegral_const,Complex.real_smul,mul_one,measureReal_def,planeLift_volume]
  rfl

def unionNoise {ι : Type*} [Fintype ι] (A : ι → NoiseSet) : NoiseSet where
  carrier := ⋃ i, (A i).carrier
  measurable := MeasurableSet.iUnion fun i => (A i).measurable
  nonnegTime := fun x hx => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (A i).nonnegTime x hi
  finiteVolume := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun i _ => (A i).finiteVolume) (measure_iUnion_fintype_le _ _)

def layerWindow (L : Layer a k) (A : NoiseSet) : Window a :=
  ⟨box A L.S, box_meas A L.measurable, by
    rw [box_size A L.measurable]
    exact ENNReal.mul_ne_top A.finiteVolume L.finite⟩

def layerTag (L : Layer a k) (A : NoiseSet) : Point → ℝ :=
  (box A L.S).indicator (fun z => L.tag z.2.2)

theorem tag_meas (L : Layer a k) (A : NoiseSet) : Measurable (layerTag L A) :=
  (L.borel.comp measurable_snd.snd).indicator (box_meas A L.measurable)

theorem tag_bound (L : Layer a k) (A : NoiseSet) (z : Point) : ‖layerTag L A z‖ ≤ k := by
  by_cases h : z ∈ box A L.S
  · rw [layerTag,indicator_of_mem h,Real.norm_of_nonneg (L.limits _ h.2).1]
    exact (L.limits _ h.2).2
  · rw [layerTag,indicator_of_notMem h,norm_zero]
    positivity

omit m in
theorem tag_atom (L : Layer a k) (p : Block) (ω : Ω) (z : Point) :
    atom (weight L) p.val.1 p.val.2 (fun _ : Ω => (1:ℝ)) (ω,z) =
      layerTag L (Tight.band p) z := by
  by_cases h : ((z.1:ℝ),z.2.1) ∈ tile p.val.1 p.val.2 <;>
    by_cases hs : z.2.2 ∈ L.S <;>
    simp [atom,lift,weight,layerTag,box,Tight.band,h,hs]

theorem raw_tag (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous]
    (L : Layer a k) (p : Block) (ω : Ω) :
    readBlock (Limit.raw D L ω) p =
      (∫ z, layerTag L (Tight.band p) z ∂D.N ω) -
        ∫ z, layerTag L (Tight.band p) z ∂intensity a := by
  obtain ⟨⟨i,c⟩,hc⟩ := p
  let p : Block := ⟨(i,c),hc⟩
  change Limit.raw D L ω (address i c) = _
  rw [Limit.raw,coordinate_at _ _ hc]
  refine (congrFun (cell_value D L hc (le_refl (stop i c))).symm ω).trans ?_
  change (∫ z in {z : Point | z.1 ≤ stop i c}, atom (weight L) i c (fun _ : Ω => (1:ℝ)) (ω,z) ∂D.N ω) -
    (∫ z in {z : Point | z.1 ≤ stop i c}, atom (weight L) i c (fun _ : Ω => (1:ℝ)) (ω,z) ∂intensity a) = _
  have e (z : Point) : atom (weight L) i c (fun _ : Ω => (1:ℝ)) (ω,z) = layerTag L (Tight.band p) z := tag_atom L p ω z
  simp_rw [e]
  have hzero (z : Point) (hz : z ∉ {z : Point | z.1 ≤ stop i c}) : layerTag L (Tight.band p) z = 0 := by
    apply indicator_of_notMem
    intro h
    exact hz ((tile_eq hc _ _).mp h.1).1.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

#print axioms raw_tag
#print axioms box_integral
end SHEUnified.L14Increment.WhiteCompoundAux
