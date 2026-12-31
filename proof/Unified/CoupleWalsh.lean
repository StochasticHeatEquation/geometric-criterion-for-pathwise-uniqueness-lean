import Unified.CoupleWhite

/-! The completed input σ-algebra of a Gaussian driver. A deterministic
cut separates each observation into two disjoint pieces. Completion lets
the almost sure sum identity determine the original observation. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
variable {Ω Δ : Type*} {L : MeasurableSpace Ω} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    (W : WhiteNoise P F)

@[instance_reducible] def whiteInput : MeasurableSpace Ω :=
  (⨆ A, MeasurableSpace.comap (W.value A) inferInstance) ⊔
    MeasurableSpace.generateFrom {s : Set Ω | P s = 0}

theorem whiteInput_le [F.IsComplete P] : whiteInput W ≤ m :=
  sup_le (iSup_le fun A => (W.measurable A).comap_le)
    (MeasurableSpace.generateFrom_le fun S hs =>
      F.le 0 S (Filtration.IsComplete.measurableSet_of_null hs 0))

theorem whiteInput_value (A : NoiseSet) : Measurable[whiteInput W] (W.value A) :=
  measurable_iff_comap_le.mpr ((le_iSup
    (fun A => MeasurableSpace.comap (W.value A) inferInstance) A).trans le_sup_left)

theorem whiteInput_null {S : Set Ω} (hs : P S = 0) : MeasurableSet[whiteInput W] S :=
  (show MeasurableSpace.generateFrom {s : Set Ω | P s = 0} ≤ whiteInput W from le_sup_right)
    S (MeasurableSpace.measurableSet_generateFrom hs)

omit [IsProbabilityMeasure P] in
private theorem completed_meas {L : MeasurableSpace Ω}
    (hn : ∀ S : Set Ω, P S = 0 → MeasurableSet[L] S)
    {X Y : Ω → ℝ} (hx : Measurable[L] X) (he : ∀ᵐ ω ∂P, Y ω = X ω) :
    Measurable[L] Y := by
  intro A hA
  have h : X ⁻¹' A =ᵐ[P] Y ⁻¹' A := by
    filter_upwards [he] with ω hw
    simp [hw]
  obtain ⟨h₁,h₂⟩ := ae_eq_set.mp h
  have hu := ((hx hA).diff (hn _ h₁)).union (hn _ h₂)
  rwa [show (X ⁻¹' A \ (X ⁻¹' A \ Y ⁻¹' A)) ∪ (Y ⁻¹' A \ X ⁻¹' A) = Y ⁻¹' A by
    ext ω; simp only [mem_union,Set.mem_sdiff]; tauto] at hu

theorem whiteInput_cut_of_past (t : ℝ≥0)
    (hnull : ∀ S : Set Ω, P S = 0 → MeasurableSet[L] S)
    (hpast : ∀ B : NoiseSet, (∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)) → Measurable[L] (W.value B)) :
    whiteInput W ≤ L ⊔ futureNoise W.value t := by
  have hn (S : Set Ω) (hs : P S = 0) : MeasurableSet[L ⊔ futureNoise W.value t] S :=
    (le_sup_left : L ≤ L ⊔ futureNoise W.value t) S (hnull S hs)
  refine sup_le (iSup_le fun A => ?_) (MeasurableSpace.generateFrom_le hn)
  let B : NoiseSet :=
    ⟨A.carrier ∩ {p | p.1 ≤ (t:ℝ)},A.measurable.inter
      (measurableSet_le measurable_fst measurable_const),
      fun p hp => A.nonnegTime p hp.1,measure_ne_top_of_subset inter_subset_left A.finiteVolume⟩
  let C : NoiseSet :=
    ⟨A.carrier \ B.carrier,A.measurable.diff B.measurable,
      fun p hp => A.nonnegTime p hp.1,measure_ne_top_of_subset sdiff_subset A.finiteVolume⟩
  have hc : ∀ p ∈ C.carrier, (t:ℝ) < p.1 :=
    fun _ hp => lt_of_not_ge fun h => hp.2 ⟨hp.1,h⟩
  have hB := hpast B (fun _ hp => hp.2)
  have hC : Measurable[futureNoise W.value t] (W.value C) :=
    measurable_iff_comap_le.mpr (le_iSup
      (fun D : {D : NoiseSet // ∀ p ∈ D.carrier, (t:ℝ) < p.1} =>
        MeasurableSpace.comap (W.value D.val) inferInstance) ⟨C,hc⟩)
  refine (completed_meas hn (X:=fun ω => W.value B ω + W.value C ω)
    ((hB.mono le_sup_left le_rfl).add (hC.mono le_sup_right le_rfl)) ?_).comap_le
  exact W.value_union_ae B C A disjoint_sdiff_right
    (union_sdiff_cancel (show B.carrier ⊆ A.carrier from inter_subset_left)).symm

theorem whiteInput_cut [F.IsComplete P] (t : ℝ≥0) :
    whiteInput W ≤ (F t ⊓ whiteInput W) ⊔ futureNoise W.value t :=
  whiteInput_cut_of_past W t
    (fun _ hs => ⟨Filtration.IsComplete.measurableSet_of_null hs t,whiteInput_null W hs⟩)
    (fun B h => measurable_iff_comap_le.mpr (le_inf (W.past t B h).comap_le
      (whiteInput_value W B).comap_le))

def liftWhite {f : Δ → Ω} (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (hi : ∀ t, Indep (G t) (MeasurableSpace.comap f (futureNoise W.value t)) Q) :
    WhiteNoise Q G where
  value A ω := W.value A (f ω)
  measurable A := (W.measurable A).comp hf.measurable
  past t A hA := (W.past t A hA).comp (ha t)
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n A c
    refine ⟨v,hv,?_⟩
    have hm : Measurable (fun ω => ∑ i, c i * W.value (A i) ω) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
    exact (Measure.map_map hm hf.measurable).symm.trans (by rw [hf.map_eq,he])
  future t := by
    have hh := hi t
    unfold futureNoise at *
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] at hh
    exact hh

end Unified.Couple
