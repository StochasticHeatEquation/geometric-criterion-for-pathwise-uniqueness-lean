import Unified.CoupleAugment

/-! Right continuity of the original filtration suffices to retain the
conditional projection identity on the usual augmentation of the joining. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}


variable [Q.IsComplete] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {V : ℝ≥0 → MeasurableSpace Ω}

/- A conditional projection at every later time descends to the right limit.
The events used at later times need agree only almost surely. -/
omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [Q.IsComplete] in
theorem visible_rightCont (hx : MeasurePreserving X Q P) {J : Filtration ℝ≥0 d}
    (hv : ∀ r S, MeasurableSet[J r] S → ∃ T, Visible Q X (F r) T ∧ S =ᵐ[Q] T)
    {t : ℝ≥0} {S : Set Δ} (hs : MeasurableSet[J.rightCont t] S) : Visible Q X (F t) S := by
  rw [Filtration.rightCont_eq] at hs
  simp only [MeasurableSpace.measurableSet_iInf] at hs
  have hr (r : ℝ≥0) (htr : t < r) : Visible Q X (F r) S := by
    obtain ⟨T,⟨g,hg,heq⟩,he⟩ := hv r S (hs r htr)
    refine ⟨g,hg,(condExp_congr_ae ?_).trans heq⟩
    filter_upwards [he] with z hz
    by_cases hp : z ∈ T <;> simp [oneOn,hp,show (z ∈ S) ↔ _ from hz]
  obtain ⟨r,htr⟩ := exists_gt t
  obtain ⟨g,hg,he⟩ := hr r htr
  refine ⟨g,?_,he⟩
  intro A hA
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro s hts
  obtain ⟨k,hk,he'⟩ := hr s hts
  have eq : g =ᵐ[P] k := by
    rw [← hx.map_eq]
    exact (ae_map_iff hx.measurable.aemeasurable
      (measurableSet_eq_fun (hg.mono (F.le r) le_rfl) (hk.mono (F.le s) le_rfl))).mpr
      (he.symm.trans he')
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hk hA)
  filter_upwards [eq] with ω hw
  simp [hw]

omit [Q.IsComplete] [F.IsComplete P] [F.IsRightContinuous] in
theorem indep_of_visible (hx : MeasurePreserving X Q P) {J : Filtration ℝ≥0 d}
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P) (t : ℝ≥0)
    (hv : ∀ S, MeasurableSet[J t] S → Visible Q X (F t) S) :
    Indep (J t) ((V t).comap X) Q := by
  rw [Indep_iff]
  rintro S _ hs ⟨A,hA,rfl⟩
  obtain ⟨g,hg,he⟩ := hv S hs
  have hm := hg.mono (F.le t) le_rfl
  have hS := J.le t _ hs
  have hint := (hx.integrable_comp hm.aestronglyMeasurable).mp (integrable_condExp.congr he)
  have h (B : Set Ω) (hB : MeasurableSet B) :
      Q.real (S ∩ X ⁻¹' B) = ∫ ω in B, g ω ∂P := by
    have hpre : MeasurableSet[m.comap X] (X ⁻¹' B) := ⟨B,hB,rfl⟩
    rw [inter_comm,← set_oneOn hS,← setIntegral_condExp hx.measurable.comap_le (int_oneOn hS) hpre,
      integral_congr_ae (ae_restrict_of_ae he)]
    exact (setIntegral_map (μ:=Q) (g:=X) hB hm.aestronglyMeasurable
      hx.measurable.aemeasurable).symm.trans (by rw [hx.map_eq])
  have h0 : Q.real S = ∫ ω, g ω ∂P := by simpa using h univ .univ
  have h1 : (∫ ω in A, g ω ∂P) = P.real A * ∫ ω, g ω ∂P := by
    simpa using independent_integral (F.le t) (hu t) (hi t) hint hg
      (A:=univ) (B:=A) .univ hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,hx.measure_preimage (hu t _ hA).nullMeasurableSet]
  change Q.real _ = Q.real _ * P.real _
  rw [h A (hu t _ hA),h0,h1,mul_comm]

theorem Joining.visible_joint (j : Joining P N Q X Y)
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P) (hc : ∀ t, N ≤ (F t ⊓ N) ⊔ V t)
    {t : ℝ≥0} {S : Set Δ} (hs : MeasurableSet[j.joint F t] S) : Visible Q X (F t) S := by
  refine visible_rightCont j.left (J:=j.augmented F) ?_ hs
  rintro r S ⟨T,hT,he⟩
  exact ⟨T,j.visible (F.le r) (hu r) (hi r) (hc r) hT,he⟩

theorem Joining.indep (j : Joining P N Q X Y)
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P) (hc : ∀ t, N ≤ (F t ⊓ N) ⊔ V t)
    (t : ℝ≥0) : Indep (j.joint F t) ((V t).comap X) Q := by
  exact indep_of_visible j.left (J:=j.joint F) hu hi t fun _ => j.visible_joint hu hi hc

end Unified.Couple
