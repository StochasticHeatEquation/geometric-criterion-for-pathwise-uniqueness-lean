import DS5Edited
import Actual.OrderedData
import Unified.CoupleAugment
import Unified.RenewEquation

/-! A fixed-start canonical realization of the regularized equation.
    The sigma field uses literally all past Borel evaluations, including
    infinite counts. The strict past is deduced, not postulated. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Unified Unified.Stable
open Unified.Couple (augment)
open SHEClosed.Actual (amplitude)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal

namespace DS5.Edited
set_option maxHeartbeats 1600000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {T : Ω → Ω} {C : Set Ω} {τ : Ω → ℝ≥0}
  {y z w : Ω → ℝ} {a : Index} {D : MarkedPRM a P F}

def counts (D : MarkedPRM a P F) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ B : {B : Set Point // MeasurableSet B ∧ ∀ p ∈ B, p.1 ≤ t},
    MeasurableSpace.comap (fun ω => D.N ω B.val) inferInstance

def Canonical (D : MarkedPRM a P F) : Prop :=
  ∀ t : ℝ≥0, F t = ⨅ s : Ioi t, augment P (counts D s.val)

theorem through (hf : Canonical D) {t s : ℝ≥0} (ht : t < s) :
    F t ≤ augment P (counts D s) := by
  rw [hf t]
  exact iInf_le (fun r : Ioi t => augment P (counts D r.val)) ⟨s,ht⟩

theorem causal_usual (hf : Canonical D) (hT : QuasiMeasurePreserving T P P)
    (h : ∀ t, Measurable[counts D t, counts D t] T) :
    ∀ t, Measurable[F t, F t] T := by
  intro t
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map,hf t,MeasurableSpace.map_iInf]
  apply le_iInf
  intro s A hA
  have hA' := (iInf_le (fun r : Ioi t => augment P (counts D r.val)) s) A hA
  obtain ⟨B,hB,e⟩ := hA'
  exact ⟨T ⁻¹' B,h s.val hB,hT.preimage_ae_eq e⟩

theorem agree_counts (hc : Change D T C τ y z w) (s : ℝ≥0) :
    counts D s ≤ agree P (C ∩ {ω | s < τ ω}) T id := by
  refine iSup_le ?_
  intro B
  rintro _ ⟨U,hU,rfl⟩
  change ∀ᵐ ω ∂P, ω ∈ C ∩ {ω | s < τ ω} →
    (D.N (T ω) B.val ∈ U ↔ D.N ω B.val ∈ U)
  filter_upwards [hc] with ω h
  rintro ⟨hC,ht⟩
  have hout (r : ℝ) : (τ ω,y ω,r) ∉ B.val :=
    fun he => not_le_of_gt ht (B.property.2 _ he)
  have eq := congrArg (fun ν : Measure Point => ν B.val) (h.2 hC).2.2.2
  simp only [Measure.add_apply,Measure.dirac_apply' _ B.property.1,
    indicator_of_notMem (hout _),add_zero] at eq
  rw [eq]

theorem past_from_counts (hf : Canonical D) (hT : QuasiMeasurePreserving T P P)
    (hc : Change D T C τ y z w) : Past P F T C τ := by
  intro t A ha
  have h (s : ℝ≥0) : ∀ᵐ ω ∂P, ω ∈ C → t < s → s < τ ω → (T ω ∈ A ↔ ω ∈ A) := by
    by_cases hts : t < s
    · obtain ⟨B,hB,e⟩ := through hf hts A ha
      have eq : ∀ᵐ ω ∂P, ω ∈ C ∩ {ω | s < τ ω} → (T ω ∈ B ↔ ω ∈ B) :=
        agree_counts hc s B hB
      filter_upwards [e,hT.ae e,eq] with ω hω hω' he
      intro hC _ hs
      exact hω'.trans ((he ⟨hC,hs⟩).trans hω.symm)
    · exact ae_of_all _ fun _ _ ht => (hts ht).elim
  filter_upwards [ae_all_iff.mpr (fun n => h (denseSeq ℝ≥0 n))] with ω hw
  intro hC ht
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr ht)
  exact hw n hC hn.1 hn.2

variable {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {ξ γ : ℝ} {A : Set ℝ}

theorem weak_pull (hT : QuasiMeasurePreserving T P P) (causal : ∀ t, Measurable[F t, F t] T)
    (h : Paths.WeakData P F a.val μ X u) :
    Paths.WeakData P F a.val μ (fun t ω => X t (T ω)) (fun t ω => u t (T ω)) := by
  refine ⟨fun t => (h.adapted t).comp (causal t),hT.ae h.initial,hT.ae h.cadlag,
    fun ha => hT.ae (h.gaussian ha),?_,?_⟩
  · have ht : Measurable[F.predictable, F.predictable] (fun s : ℝ≥0 × Ω => (s.1,T s.2)) := by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
      apply measurableSpace_le_predictable_of_measurableSet
      · intro B hb
        exact measurableSet_predictable_singleton_bot_prod (𝓕:=F) (causal _ hb)
      · intro t B hb
        exact measurableSet_predictable_Ioi_prod (𝓕:=F) (causal t hb)
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.comp h.predictable ((ht.comp measurable_fst).prodMk measurable_snd)
  · exact (hT.prodMap (QuasiMeasurePreserving.id
      (volume.restrict (Ioi (0:ℝ))))).ae h.leftDensity

theorem original_field (hξ : 0 < ξ) (hγ : 0 ≤ γ)
    (ha : OrdConnected A) (hb : a.val < 2 → Bornology.IsBounded A)
    (hu : a.val = 2 → A = univ) (u : Paths.Field Ω) (f : ℝ → ℝ) :
    (fun p : Ω × Point => markField 1
      (amplitude (Scheme.regularized ξ hξ A ha hb hu) γ u) f p.1 p.2) =
      test A ξ γ u f := by
  funext p
  have hn : 0 ≤ ((u p.2.1 p.1 p.2.2.1 : ℝ)+ξ)^γ - ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left
      (u p.2.1 p.1 p.2.2.1).coe_nonneg) hγ)
  by_cases h : p.2.2.1 ∈ A <;>
    simp [test,coeff,markField,amplitude,h,Real.coe_toNNReal _ hn]

variable [F.IsComplete P] [F.IsRightContinuous]

/-- A full all-times weak-test identity on the original driver, for the
    regularized MarkedPath object used by the strong-map work. Apply at each
    fixed start. The conditional version uses this statement on each fibre. -/
theorem marked_source (hf : Canonical D) (hT : QuasiMeasurePreserving T P P)
    (hcau : ∀ t, Measurable[counts D t, counts D t] T)
    (hc : Change D T C τ y z w) (hξ : 0 < ξ) (ha : OrdConnected A)
    (hb : a.val < 2 → Bornology.IsBounded A) (hu : a.val = 2 → A = univ)
    (h : MarkedPath D (.regularized ξ hξ A ha hb hu) γ μ X u) :
    let V := fun t ω => X t (T ω)
    let v := fun t ω => u t (T ω)
    Paths.WeakData P F a.val μ V v ∧
    ∀ f, Gaussian.IsTest f → ∃ J,
      Compensated D (test A ξ γ v f) J ∧
      Shift.Dynamics P (fun _ => μ) V f
        (fun t ω => J t ω + step C τ
          (fun r => f (y r) * impulse A ξ γ u τ y z w r) t ω) := by
  have causal := causal_usual hf hT hcau
  have hp := past_from_counts hf hT hc
  have hγ : 0 ≤ γ :=
    (div_nonneg zero_le_one (zero_lt_one.trans a.property.1).le).trans h.range.1
  refine ⟨weak_pull (a:=a) hT causal h.data,?_⟩
  intro f ht
  obtain ⟨hi,I,hI,he⟩ := h.equation f ht
  rw [original_field (a:=a) hξ hγ ha hb hu u f] at hI
  obtain ⟨J,hJ,eq⟩ := regular_test hT causal hp hc hI
  refine ⟨J,hJ,?_⟩
  filter_upwards [hT.ae he,eq] with ω hw heq
  refine ⟨hi,?_⟩
  intro t
  obtain ⟨h1,h2,h3,h4⟩ := hw t
  rw [heq t] at h4
  exact ⟨h1,h2,h3,h4⟩

#print axioms through
#print axioms causal_usual
#print axioms agree_counts
#print axioms past_from_counts
#print axioms weak_pull
#print axioms original_field
#print axioms marked_source
end DS5.Edited
