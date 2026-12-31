import Unified.ResolveCondition

/-! Complete count information splits into past observations and future
counts. A filtered map preserving the future independence therefore
pulls the actual marked random measure back with its chosen versions. -/
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable

variable {Ω Δ : Type*} {L : MeasurableSpace Ω} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {f : Δ → Ω} {a : Index} (D : MarkedPRM a P F)

@[instance_reducible] def jumpInput : MeasurableSpace Ω :=
  (⨆ A, MeasurableSpace.comap (D.count A) inferInstance) ⊔
    MeasurableSpace.generateFrom {s : Set Ω | P s = 0}

theorem jumpInput_count (A : Window a) : Measurable[jumpInput D] (D.count A) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_left
    (le_iSup (fun A => MeasurableSpace.comap (D.count A) inferInstance) A))

theorem jumpInput_le [F.IsComplete P] : jumpInput D ≤ m :=
  sup_le (iSup_le fun A => (D.measurable A).comap_le)
    (generateFrom_le fun _ hS => F.le 0 _ (Filtration.IsComplete.measurableSet_of_null
      (𝓕 := F) (μ := P) hS 0))

private theorem count_split (A : Window a) (t : ℝ≥0) :
    ∃ B C : Window a, (∀ p ∈ B.carrier, p.1 ≤ t) ∧ (∀ p ∈ C.carrier, t < p.1) ∧
      D.count A =ᵐ[P] D.count B + D.count C := by
  let B := A.take {p | p.1 ≤ t} (measurableSet_le measurable_fst measurable_const)
  let C := A.take {p | t < p.1} (measurableSet_lt measurable_const measurable_fst)
  have hd : Disjoint B.carrier C.carrier :=
    disjoint_left.mpr fun p hb hc => (not_lt.mpr (show p.1 ≤ t from hb.2)) hc.2
  have hu : A.carrier = B.carrier ∪ C.carrier := by
    ext p
    simp only [B,C,Window.take,mem_union,mem_inter_iff,mem_ofPred_eq]
    grind
  refine ⟨B,C,fun _ h => h.2,fun _ h => h.2,?_⟩
  filter_upwards [D.version A,D.version B,D.version C] with ω ha hb hc
  rw [hu,measure_union hd C.measurable,hb,hc,← Nat.cast_add] at ha
  exact Nat.cast_injective (R:=ℝ≥0∞) ha.symm

theorem jumpInput_cut_of_past (t : ℝ≥0)
    (hnull : ∀ S : Set Ω, P S = 0 → MeasurableSet[L] S)
    (hpast : ∀ B : Window a, (∀ p ∈ B.carrier, p.1 ≤ t) → Measurable[L] (D.count B)) :
    jumpInput D ≤ L ⊔ futureCounts D.count t := by
  let J := L ⊔ futureCounts D.count t
  let : MeasurableSpace Ω := m
  have hn : MeasurableSpace.generateFrom {s : Set Ω | P s = 0} ≤ J :=
    le_sup_of_le_left (generateFrom_le hnull)
  have hz {S : Set Ω} (hS : P S = 0) : MeasurableSet[J] S :=
    hn _ (measurableSet_generateFrom hS)
  refine sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_) hn
  obtain ⟨B,C,hb,hc,he⟩ := count_split D A t
  have hp : Measurable[J] (D.count B) := (hpast B hb).mono le_sup_left le_rfl
  have hf : Measurable[J] (D.count C) := measurable_iff_comap_le.mpr
    (le_sup_of_le_right (le_iSup (fun S : {W : Window a // ∀ p ∈ W.carrier, t < p.1} =>
      MeasurableSpace.comap (D.count S.val) inferInstance) ⟨C,hc⟩))
  intro S hS
  let U := D.count A ⁻¹' S
  let V := (D.count B + D.count C) ⁻¹' S
  have hv : MeasurableSet[J] V := (hp.add hf) hS
  have heq : U =ᵐ[P] V := by
    filter_upwards [he] with ω hw
    simp only [U,V,mem_preimage,hw]
  have h1 : MeasurableSet[J] (U \ V) := hz (ae_subset.mp (heq.mono fun _ h => h.mp))
  have h2 : MeasurableSet[J] (V \ U) := hz (ae_subset.mp (heq.mono fun _ h => h.mpr))
  have hid : U = (V \ (V \ U)) ∪ (U \ V) := by grind
  change MeasurableSet[J] U
  rw [hid]
  exact (hv.diff h2).union h1

theorem jumpInput_cut [F.IsComplete P] (t : ℝ≥0) :
    jumpInput D ≤ (F t ⊓ jumpInput D) ⊔ futureCounts D.count t :=
  jumpInput_cut_of_past D t
    (fun S hs => ⟨Filtration.IsComplete.measurableSet_of_null hs t,
      (le_sup_right : generateFrom {s : Set Ω | P s = 0} ≤ jumpInput D) S
        (measurableSet_generateFrom hs)⟩)
    (fun B h => measurable_iff_comap_le.mpr (le_inf (D.past t B h).comap_le
      (jumpInput_count D B).comap_le))

def liftPRM (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (hi : ∀ t, Indep (G t) (MeasurableSpace.comap f (futureCounts D.count t)) Q) :
    MarkedPRM a Q G where
  N ω := D.N (f ω)
  eval S hS := (D.eval S hS).comp hf.measurable
  count A ω := D.count A (f ω)
  measurable A := (D.measurable A).comp hf.measurable
  version A := hf.quasiMeasurePreserving.ae (D.version A)
  law A := by
    change Q.map (D.count A ∘ f) = _
    rw [← Measure.map_map (D.measurable A) hf.measurable,hf.map_eq,D.law]
  disjoint n A hd := by
    have hm (S : Window a) : Q.map (D.count S ∘ f) = P.map (D.count S) := by
      rw [← Measure.map_map (D.measurable S) hf.measurable,hf.map_eq]
    have hj : Measurable (fun ω i => D.count (A i) ω) :=
      measurable_pi_iff.mpr fun i => D.measurable _
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((D.measurable (A i)).comp hf.measurable).aemeasurable)).mpr
    simp only [hm]
    rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable)]
    exact (Measure.map_map hj hf.measurable).symm.trans (by rw [hf.map_eq])
  past t A hA := (D.past t A hA).comp (ha t)
  future t := by
    have h := hi t
    unfold futureCounts at *
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp] at h
    exact h

end Unified.Couple
#print axioms Unified.Couple.jumpInput_le
#print axioms Unified.Couple.jumpInput_count
#print axioms Unified.Couple.jumpInput_cut
#print axioms Unified.Couple.liftPRM
