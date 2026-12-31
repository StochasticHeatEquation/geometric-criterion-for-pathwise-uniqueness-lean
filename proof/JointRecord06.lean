import Unified.CoupleExists
import Unified.CoupleUsual
import Unified.TailInterface

/-! A relative product from the raw joint law. The input filtration need not satisfy
the usual conditions. Completion and right limits are taken on the joining. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Couple SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group06.Joint
universe u
variable {Ω : Type u} {Δ B : Type*} {N : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [b : MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {X Y : Δ → Ω} {V L : ℝ≥0 → MeasurableSpace Ω}

theorem same_event (j : Joining P N Q X Y) {A : Set Ω} (ha : MeasurableSet[N] A) :
    (X ⁻¹' A) =ᵐ[Q] (Y ⁻¹' A) := by
  have hz (S : Set Ω) (hs : MeasurableSet[N] S) : Q (X ⁻¹' Sᶜ ∩ Y ⁻¹' S) = 0 := by
    have h := j.le _ hs
    have hm : Measurable[N] (oneOn S) := measurable_const.indicator hs
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [j.rect _ _ h.compl h, condExp_of_stronglyMeasurable j.le hm.stronglyMeasurable
      (int_oneOn h), set_oneOn h, compl_inter_self, measureReal_empty]
  have hn (S : Set Ω) (hs : MeasurableSet[N] S) :
      ∀ᵐ z ∂Q, z ∉ X ⁻¹' Sᶜ ∩ Y ⁻¹' S := by
    rw [ae_iff]
    simp only [not_not]
    exact hz S hs
  filter_upwards [hn A ha, hn Aᶜ ha.compl] with z h k
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff] at h k
  exact (show X z ∈ A ↔ Y z ∈ A from by tauto)

theorem same_record [StandardBorelSpace B] (j : Joining P N Q X Y) {Z : Ω → B}
    (hz : Measurable[N] Z) : Z ∘ X =ᵐ[Q] Z ∘ Y := by
  obtain ⟨A,hA,sep⟩ := exists_seq_separating (α := B) MeasurableSet.univ univ
  filter_upwards [ae_all_iff.mpr (fun n => same_event j (hz (hA n)))] with z he
  exact sep _ (mem_univ _) _ (mem_univ _) fun n => he n

theorem pred_pull {G : Filtration ℝ≥0 d}
    (hx : ∀ t, @Measurable Δ Ω (G t) (F t) X)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (hp : PredictableField F H) :
    PredictableField G (fun t z y => H t (X z) y) := by
  have h : @Measurable (ℝ≥0 × Δ) (ℝ≥0 × Ω) G.predictable F.predictable (Prod.map id X) := by
    refine @measurable_generateFrom _ _ G.predictable _ (Prod.map id X) ?_
    rintro _ (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact measurableSet_predictable_singleton_bot_prod (𝓕:=G) (hx ⊥ hA)
    · exact measurableSet_predictable_Ioi_prod (𝓕:=G) (hx t hA)
  exact Measurable.comp hp (h.prodMap (measurable_id (α:=ℝ)))

variable [Q.IsComplete]

theorem indep_augmented (j : Joining P N Q X Y)
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P)
    (hc : ∀ t, N ≤ (F t ⊓ N) ⊔ V t) (t : ℝ≥0) :
    Indep (j.augmented F t) ((V t).comap X) Q := by
  refine indep_of_visible j.left (J:=j.augmented F) hu hi t ?_
  rintro S ⟨T,hT,he⟩
  obtain ⟨g,hg,hg'⟩ := j.visible (F.le t) (hu t) (hi t) (hc t) hT
  refine ⟨g,hg,(condExp_congr_ae ?_).trans hg'⟩
  filter_upwards [he] with z hz
  by_cases h : z ∈ T <;> simp [oneOn,h,show (z ∈ S) ↔ _ from hz]

theorem indep_usual (j : Joining P N Q X Y)
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P)
    (hc : ∀ t, N ≤ (F t ⊓ N) ⊔ V t)
    (ha : Antitone V) (hsep : ∀ t, V t ≤ ⨆ r : Set.Ioi t, V r.val) (t : ℝ≥0) :
    Indep (j.joint F t) ((V t).comap X) Q := by
  refine indep_of_indep_of_le_right (m₂ := (⨆ r : Set.Ioi t, V r.val).comap X)
    ?_ (MeasurableSpace.comap_mono (hsep t))
  rw [MeasurableSpace.comap_iSup]
  apply Indep.symm
  refine indep_iSup_of_antitone ?_ (fun r =>
    (MeasurableSpace.comap_mono (hu r.val)).trans j.left.measurable.comap_le)
    ((j.joint F).le t) (fun _ _ h => MeasurableSpace.comap_mono (ha h))
  intro r
  refine (indep_of_indep_of_le_left (indep_augmented j hu hi hc r.val) ?_).symm
  rw [Joining.joint, Filtration.rightCont_eq]
  exact iInf₂_le r.val r.property

/-- The record Z and both coordinates live on a single completed relative product.
The conditional law is specified by Joining.rect for every pair of measurable
events, and Joining.project gives its conditional probability given X. -/
theorem product_noise_compatibility [StandardBorelSpace Ω] [StandardBorelSpace B]
    (Z : Ω → B) (hz : Measurable Z)
    (hu : ∀ t, V t ≤ m) (hi : ∀ t, Indep (F t) (V t) P)
    (hl : ∀ t, L t ≤ F t ⊓ b.comap Z) (cut : ∀ t, b.comap Z ≤ L t ⊔ V t)
    (ha : Antitone V) (hsep : ∀ t, V t ≤ ⨆ r : Set.Ioi t, V r.val) :
    (∀ t, ∀ f : Ω → ℝ, Integrable f P → Measurable[F t] f →
      P[f | b.comap Z] =ᵐ[P] P[f | L t]) ∧
    ∃ (T : Type u) (_ : MeasurableSpace T) (R : Measure T)
      (_ : IsProbabilityMeasure R) (_ : R.IsComplete) (x y : T → Ω)
      (j : Joining P (b.comap Z) R x y),
      Z ∘ x =ᵐ[R] Z ∘ y ∧
      (j.joint F).IsComplete R ∧ (j.joint F).IsRightContinuous ∧
      (∀ t, Indep (j.joint F t) ((V t).comap x) R) ∧
      (∀ H, PredictableField F H →
        PredictableField (j.joint F) (fun t z a => H t (x z) a) ∧
        PredictableField (j.joint F) (fun t z a => H t (y z) a)) := by
  refine ⟨fun t _ hf hm => condExp_of_past_cut (F.le t) (hu t) hz.comap_le
    (hi t) (hl t) (cut t) hf hm, ?_⟩
  obtain ⟨T,d',R,hR,hr,x,y,j⟩ := joining_exists hz.comap_le (core_standard P)
  refine ⟨T,d',R,hR,hr,x,y,j,same_record j (measurable_iff_comap_le.mpr le_rfl),
    inferInstance,inferInstance,indep_usual j hu hi ?_ ha hsep,fun H h =>
      ⟨pred_pull (j.left_past F) h,pred_pull (j.right_past F) h⟩⟩
  exact fun t => (cut t).trans (sup_le_sup (hl t) le_rfl)

end Group06.Joint
#print axioms Group06.Joint.product_noise_compatibility
