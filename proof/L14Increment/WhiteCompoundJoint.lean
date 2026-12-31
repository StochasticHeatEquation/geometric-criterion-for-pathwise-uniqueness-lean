import L14Increment.WhiteCompoundLayer

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment.WhiteCompoundAux
open SHEClosed.Actual SHEClosed.Actual.Tight SHEClosed.Actual.Limit PathSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {k : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weightedTag (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (z : Point) :=
  ∑ i, w i * layerTag L (A i) z

omit [DecidableEq ι] in
theorem weighted_meas (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) :
    Measurable (weightedTag L A w) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (tag_meas L (A i))

omit [DecidableEq ι] in
theorem weighted_bound (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (z : Point) :
    ‖weightedTag L A w z‖ ≤ ∑ i, |w i| * (k:ℝ) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Real.norm_eq_abs (w i)]
  exact mul_le_mul_of_nonneg_left (tag_bound L (A i) z) (abs_nonneg _)

omit [DecidableEq ι] in
theorem tag_zero_of_union_notMem (L : Layer a k) (A : ι → NoiseSet) (i : ι)
    {z : Point} (hz : z ∉ (layerWindow L (unionNoise A)).carrier) :
    layerTag L (A i) z = 0 := by
  apply indicator_of_notMem
  intro h
  exact hz ⟨mem_iUnion.mpr ⟨i,h.1⟩,h.2⟩

theorem weighted_integral (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ)
    (μ : Measure Point) (hf : μ (layerWindow L (unionNoise A)).carrier ≠ ∞) :
    (∫ z in (layerWindow L (unionNoise A)).carrier, weightedTag L A w z ∂μ) =
      ∑ i, w i * ∫ z, layerTag L (A i) z ∂μ := by
  let B := layerWindow L (unionNoise A)
  let : IsFiniteMeasure (μ.restrict B.carrier) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact lt_top_iff_ne_top.mpr hf⟩
  have hi (i : ι) : Integrable (layerTag L (A i)) (μ.restrict B.carrier) :=
    Integrable.of_bound (tag_meas L (A i)).aestronglyMeasurable k
      (ae_of_all _ (tag_bound L (A i)))
  unfold weightedTag
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun z hz => tag_zero_of_union_notMem L A i hz

theorem raw_sum (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous]
    (L : Layer a k) (p : ι → Block) (w : ι → ℝ) :
    (fun ω => ∑ i, w i * readBlock (Limit.raw D L ω) (p i)) =ᵐ[P]
      SWin D (layerWindow L (unionNoise (Tight.band ∘ p))) (weightedTag L (Tight.band ∘ p) w) := by
  let A := Tight.band ∘ p
  let B := layerWindow L (unionNoise A)
  filter_upwards [D.version B] with ω h
  have hf : D.N ω B.carrier ≠ ∞ := by rw [h]; simp
  unfold SWin
  rw [weighted_integral L A w (D.N ω) hf,weighted_integral L A w (intensity a) B.finite,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [raw_tag D L (p i) ω,mul_sub]
  rfl

theorem cumulant_zero (t : ℝ) : cumulant t 0 = 0 := by simp [cumulant,phase]

def pieceTerm (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ)
    (s : ι → Bool) : Point → ℂ :=
  (box (piece A s) L.S).indicator (fun z => cumulant t (weightSum w s * L.tag z.2.2))

omit [DecidableEq ι] in
theorem pieceTerm_meas (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ) (s : ι → Bool) :
    Measurable (pieceTerm L A w t s) :=
  ((cumulant_cont t).measurable.comp (measurable_const.mul (L.borel.comp measurable_snd.snd))).indicator
    (box_meas (piece A s) L.measurable)

omit [DecidableEq ι] in
theorem pieceTerm_bound (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ)
    (s : ι → Bool) (z : Point) :
    ‖pieceTerm L A w t s z‖ ≤ 2 + |t| * (|weightSum w s| * (k:ℝ)) := by
  by_cases h : z ∈ box (piece A s) L.S
  · rw [pieceTerm,indicator_of_mem h]
    refine (cumulant_bound _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (L.limits _ h.2).1]
    gcongr
    exact (L.limits _ h.2).2
  · rw [pieceTerm,indicator_of_notMem h,norm_zero]
    positivity

theorem cumulant_piece (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ) (z : Point) :
    cumulant t (weightedTag L A w z) = ∑ s : ι → Bool, pieceTerm L A w t s z := by
  classical
  by_cases hz : z.2.2 ∈ L.S
  · by_cases hu : ∃ i, ((z.1:ℝ),z.2.1) ∈ (A i).carrier
    · obtain ⟨i,hi⟩ := hu
      obtain ⟨s,hs⟩ := has_piece A i hi
      have hbox : z ∈ box (piece A s) L.S := ⟨hs,hz⟩
      have e : weightedTag L A w z = weightSum w s * L.tag z.2.2 := by
        unfold weightedTag weightSum
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hh : s j = true
        · have hm : z ∈ box (A j) L.S := ⟨(hs.2 j).mpr hh,hz⟩
          simp [layerTag,indicator_of_mem hm,hh]
        · have hn : z ∉ box (A j) L.S := fun h => hh ((hs.2 j).mp h.1)
          simp [layerTag,indicator_of_notMem hn,hh]
      rw [e,Finset.sum_eq_single s]
      · rw [pieceTerm,indicator_of_mem hbox]
      · intro r hr hne
        unfold pieceTerm
        apply indicator_of_notMem
        intro h
        exact disjoint_left.mp (disjoint_piece A hne) h.1 hs
      · simp
    · have e : weightedTag L A w z = 0 := by
        unfold weightedTag
        apply Finset.sum_eq_zero
        intro i hi
        rw [layerTag,indicator_of_notMem (fun h : z ∈ box (A i) L.S => hu ⟨i,h.1⟩),mul_zero]
      rw [e,cumulant_zero]
      symm
      apply Finset.sum_eq_zero
      intro s hs
      unfold pieceTerm
      apply indicator_of_notMem
      intro h
      exact hu h.1.1
  · have e : weightedTag L A w z = 0 := by
      unfold weightedTag
      apply Finset.sum_eq_zero
      intro i hi
      rw [layerTag,indicator_of_notMem (fun h : z ∈ box (A i) L.S => hz h.2),mul_zero]
    rw [e,cumulant_zero]
    symm
    apply Finset.sum_eq_zero
    intro s hs
    unfold pieceTerm
    apply indicator_of_notMem
    intro h
    exact hz h.2

theorem cumulant_integral_piece (L : Layer a k) (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ) :
    (∫ z in (layerWindow L (unionNoise A)).carrier,
      cumulant t (weightedTag L A w z) ∂intensity a) =
      ∑ s : ι → Bool, (volume.real (piece A s).carrier : ℂ) *
        ∫ b in L.S, cumulant t (weightSum w s * L.tag b) ∂marks a := by
  let B := layerWindow L (unionNoise A)
  have : IsFiniteMeasure ((intensity a).restrict B.carrier) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact lt_top_iff_ne_top.mpr B.finite⟩
  have hI (s : ι → Bool) : Integrable (pieceTerm L A w t s) ((intensity a).restrict B.carrier) :=
    Integrable.of_bound (pieceTerm_meas L A w t s).aestronglyMeasurable _
      (ae_of_all _ (pieceTerm_bound L A w t s))
  simp_rw [cumulant_piece L A w t]
  rw [integral_finsetSum _ (fun s _ => hI s)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [pieceTerm,integral_indicator (box_meas (piece A s) L.measurable)]
    exact box_integral (piece A s) L.measurable (fun b => cumulant t (weightSum w s * L.tag b))
  · intro z hz
    unfold pieceTerm
    apply indicator_of_notMem
    intro h
    obtain ⟨i,hi⟩ := h.1.1
    exact hz ⟨mem_iUnion.mpr ⟨i,hi⟩,h.2⟩

/-- Exact finite-layer joint characteristic function of the original PRM
raw coordinates, for any bounded deterministic retained mark layer. -/
theorem layer_cf (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous]
    (L : Layer a k) (p : ι → Block) (w : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i, w i * readBlock (Limit.raw D L ω) (p i))) t =
      ∏ s : ι → Bool, Complex.exp ((volume.real (piece (Tight.band ∘ p) s).carrier : ℂ) *
        ∫ b in L.S, cumulant t (weightSum w s * L.tag b) ∂marks a) := by
  let A := Tight.band ∘ p
  rw [Measure.map_congr (raw_sum D L p w)]
  rw [bounded_cf D (layerWindow L (unionNoise A)) (weighted_meas L A w)
    (weighted_bound L A w),cumulant_integral_piece,Complex.exp_sum]

#print axioms layer_cf
end SHEUnified.L14Increment.WhiteCompoundAux
