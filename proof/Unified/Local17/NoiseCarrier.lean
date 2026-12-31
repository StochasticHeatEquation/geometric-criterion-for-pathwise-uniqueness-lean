import Actual.WeakExistence

/-! Change only the carrier of the driver by a measurable equivalence.
Right continuity and completeness are transported before applying
prescribed-noise existence on the extension. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Carrier
open SHEClosed.Actual.Tight

variable {Ω : Type*} {Λ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
    (e : Λ ≃ᵐ Ω) {P : Measure Ω} {F : Filtration ℝ≥0 m}

def law (e : Λ ≃ᵐ Ω) (P : Measure Ω) := P.map e.symm

instance probability [IsProbabilityMeasure P] : IsProbabilityMeasure (law e P) := by
  refine ⟨?_⟩
  rw [law,MeasurableEquiv.map_apply,preimage_univ,measure_univ]

theorem preserving : MeasurePreserving e (law e P) P :=
  ⟨e.measurable,e.map_map_symm⟩

def past (e : Λ ≃ᵐ Ω) (F : Filtration ℝ≥0 m) : Filtration ℝ≥0 l where
  seq t := (F t).comap e
  mono' _ _ h := MeasurableSpace.comap_mono (F.mono h)
  le' t := (MeasurableSpace.comap_mono (F.le t)).trans e.measurable.comap_le

theorem past_iff {s : Set Λ} (t : ℝ≥0) :
    MeasurableSet[past e F t] s ↔ MeasurableSet[F t] (e.symm ⁻¹' s) := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [show e.symm ⁻¹' (e ⁻¹' u) = u by ext x; simp]
    exact hu
  · exact fun h => ⟨_,h,by ext x; simp⟩

instance right [F.IsRightContinuous] : (past e F).IsRightContinuous where
  RC := by
    intro t s hs
    apply (past_iff e t).mpr
    apply Filtration.IsRightContinuous.measurableSet
    rw [Filtration.rightCont_eq] at hs ⊢
    simp only [MeasurableSpace.measurableSet_iInf] at hs ⊢
    exact fun j hj => (past_iff e j).mp (hs j hj)

instance complete [F.IsComplete P] : (past e F).IsComplete (law e P) where
  measurableSet_of_null := by
    intro s hs t
    rw [law,MeasurableEquiv.map_apply] at hs
    exact (past_iff e t).mpr (Filtration.IsComplete.measurableSet_of_null hs t)

theorem law_preimage (v : Set Ω) : law e P (e ⁻¹' v) = P v := by
  rw [law,MeasurableEquiv.map_apply]
  congr 1
  ext
  simp

theorem independence {G J : MeasurableSpace Ω} (h : Indep G J P) :
    Indep (G.comap e) (J.comap e) (law (m:=m) e P) := by
  let : MeasurableSpace Ω := m
  rw [Indep_iff]
  rintro _ _ ⟨s,hs,rfl⟩ ⟨u,hu,rfl⟩
  rw [← preimage_inter,law_preimage (m:=m) e,law_preimage (m:=m) e,law_preimage (m:=m) e]
  exact (Indep_iff _ _ _).mp h s u hs hu

variable [IsProbabilityMeasure P] {a : Stable.Index}

def white (W : WhiteNoise P F) : WhiteNoise (law e P) (past e F) where
  value A := W.value A ∘ e
  measurable A := (W.measurable A).comp e.measurable
  gaussian n A c := by
    obtain ⟨v,hv,h⟩ := W.gaussian n A c
    refine ⟨v,hv,?_⟩
    change (law e P).map ((fun ω => ∑ i, c i * W.value (A i) ω) ∘ e) = _
    have hm : Measurable (fun ω => ∑ i, c i * W.value (A i) ω) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
    rw [← Measure.map_map hm e.measurable,(preserving e).map_eq,h]
  past t A ha := (W.past t A ha).comp (Measurable.of_comap_le le_rfl)
  future t := by
    have h := independence e (W.future t)
    unfold futureNoise at h ⊢
    rw [MeasurableSpace.comap_iSup] at h
    simp_rw [MeasurableSpace.comap_comp] at h
    exact h

def jump (D : Stable.MarkedPRM a P F) : Stable.MarkedPRM a (law e P) (past e F) :=
  pull_driver D (preserving e) (fun _ => le_rfl) fun t => by
    have h := independence e (D.future t)
    unfold Stable.futureCounts at h ⊢
    rw [MeasurableSpace.comap_iSup] at h
    simp_rw [MeasurableSpace.comap_comp] at h
    exact h

end Unified.Local17.Carrier

#check Unified.Local17.Carrier.law
#print axioms Unified.Local17.Carrier.law
#check Unified.Local17.Carrier.probability
#print axioms Unified.Local17.Carrier.probability
#check Unified.Local17.Carrier.preserving
#print axioms Unified.Local17.Carrier.preserving
#check Unified.Local17.Carrier.past
#print axioms Unified.Local17.Carrier.past
#check Unified.Local17.Carrier.past_iff
#print axioms Unified.Local17.Carrier.past_iff
#check Unified.Local17.Carrier.right
#print axioms Unified.Local17.Carrier.right
#check Unified.Local17.Carrier.complete
#print axioms Unified.Local17.Carrier.complete
#check Unified.Local17.Carrier.law_preimage
#print axioms Unified.Local17.Carrier.law_preimage
#check Unified.Local17.Carrier.independence
#print axioms Unified.Local17.Carrier.independence
#check Unified.Local17.Carrier.white
#print axioms Unified.Local17.Carrier.white
#check Unified.Local17.Carrier.jump
#print axioms Unified.Local17.Carrier.jump
