/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/Restart.lean. -/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Predictability of explicit restarts. The mark at the right endpoint
uses the old segment, even when two successive intervals touch. -/
@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace G17Closed.Conditional.Restart
noncomputable section
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

theorem after {S : Ω → ℝ≥0} (hs : IsStoppingTime F (fun ω => S ω))
    {A : Set Ω} (ha : MeasurableSet[hs.measurableSpace] A) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | S p.2 < p.1 ∧ p.2 ∈ A} := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have eq : {p : ℝ≥0 × Ω | S p.2 < p.1 ∧ p.2 ∈ A} =
      ⋃ q ∈ D, Ioi q ×ˢ (A ∩ {ω | S ω ≤ q}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨hlt,hA⟩
      obtain ⟨q,hq,hq'⟩ := hd.exists_between hlt
      exact ⟨q,hq,hq'.2,hA,hq'.1.le⟩
    · rintro ⟨q,_,ht,hA,hq⟩
      exact ⟨hq.trans_lt ht,hA⟩
  rw [eq]
  refine MeasurableSet.biUnion hD fun q _ => measurableSet_predictable_Ioi_prod ?_
  simpa only [WithTop.coe_le_coe] using ((hs.measurableSet A).mp ha).2 q

theorem active {S : Ω → ℝ≥0} (hs : IsStoppingTime F (fun ω => S ω)) :
    MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | S p.2 < p.1} := by
  simpa using after hs (A := univ) MeasurableSet.univ

theorem masked {B : Type*} [MeasurableSpace B] {S : Ω → ℝ≥0}
    (hs : IsStoppingTime F (fun ω => S ω)) {Z : Ω → B} (hz : Measurable[hs.measurableSpace] Z)
    (b : B) : Measurable[F.predictable]
      (fun p : ℝ≥0 × Ω => if S p.2 < p.1 then Z p.2 else b) := by
  intro s h
  have h1 := after hs (hz h)
  by_cases hb : b ∈ s
  · refine ((active hs).compl.union h1).congr ?_
    ext p
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, mem_preimage]
    by_cases hlt : S p.2 < p.1 <;> simp [hlt,hb]
  · refine h1.congr ?_
    ext p
    simp only [mem_ofPred_eq, mem_preimage]
    by_cases hlt : S p.2 < p.1 <;> simp [hlt,hb]

theorem time (F : Filtration ℝ≥0 m) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => p.1) := by
  apply measurable_of_Ioi
  intro x
  simpa [Set.prod_univ] using
    (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := x) MeasurableSet.univ)

variable {B : Type*} [MeasurableSpace B]

def segment (S T : Ω → ℝ≥0) (Z : Ω → B) (a : B × ℝ × ℝ → ℝ≥0)
    (p : (ℝ≥0 × Ω) × ℝ) : ℝ≥0∞ :=
  if S p.1.2 < p.1.1 ∧ p.1.1 ≤ T p.1.2 then
    ↑(a (Z p.1.2, (p.1.1 : ℝ) - S p.1.2, p.2)) else 0

theorem segment_measurable {S T : Ω → ℝ≥0}
    (hs : IsStoppingTime F (fun ω => S ω)) (ht : IsStoppingTime F (fun ω => T ω))
    {Z : Ω → B} (hz : Measurable[hs.measurableSpace] Z)
    {a : B × ℝ × ℝ → ℝ≥0} (ha : Measurable a) :
    Measurable[F.predictable.prod (borel ℝ)] (segment S T Z a) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  cases isEmpty_or_nonempty Ω with
  | inl h => exact measurable_of_empty _
  | inr h =>
    have hs' : Measurable[hs.measurableSpace] S := by
      apply measurable_of_Iic
      intro i
      simpa only [WithTop.coe_le_coe, preimage, mem_Iic] using hs.measurableSet_le' i
    let U := {p : ℝ≥0 × Ω | S p.2 < p.1 ∧ p.1 ≤ T p.2}
    have hu : MeasurableSet U := by
      refine ((active hs).diff (active ht)).congr ?_
      ext p
      simp [U]
    have hd := (NNReal.continuous_coe.measurable.comp (time F)).sub
      (NNReal.continuous_coe.measurable.comp (masked hs hs' 0))
    have hm := (masked hs hz (Z h.some)).prodMk hd
    have he := ENNReal.continuous_coe.measurable.comp (ha.comp
      ((hm.fst.comp measurable_fst).prodMk
        ((hm.snd.comp measurable_fst).prodMk (measurable_snd (α := ℝ≥0 × Ω) (β := ℝ)))))
    change Measurable (segment S T Z a)
    convert he.indicator (hu.preimage measurable_fst) using 1
    funext p
    by_cases hp : p.1 ∈ U
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' U from hp)]
      simp [segment, hp.1, hp.2, Function.comp_def]
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' U from hp)]
      exact ite_eq_right hp

/-- The finite-valued stopping-time form of restart-predictability. A Borel
spatial profile at time zero includes every constant initial value. -/
theorem restart_predictability (S : ℕ → Ω → ℝ≥0)
    (hs : ∀ i, IsStoppingTime F (fun ω => S i ω))
    (hzero : ∀ ω, S 0 ω = 0) (hu : ∀ ω t, ∃ i, t < S i ω)
    (Z : ℕ → Ω → B) (hz : ∀ i, Measurable[(hs i).measurableSpace] (Z i))
    (a : ℕ → B × ℝ × ℝ → ℝ≥0) (ha : ∀ i, Measurable (a i))
    (v : ℝ≥0 → Ω → ℝ → ℝ≥0) (z : ℝ → ℝ≥0) (hZ : Measurable z)
    (h0 : ∀ ω y, v 0 ω y = z y)
    (hv : ∀ i ω t y, S i ω < t → t ≤ S (i+1) ω →
      v t ω y = a i (Z i ω, (t : ℝ) - S i ω, y)) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let W := fun i => segment (S i) (S (i+1)) (Z i) (a i)
  have hW : Measurable (fun p => ⨆ i, W i p) :=
    Measurable.iSup fun i => segment_measurable (hs i) (hs (i+1)) (hz i) (ha i)
  have htime : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) := (time F).comp measurable_fst
  have he : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => if p.1.1 = 0 then z p.2 else (⨆ i, W i p).toNNReal) :=
    Measurable.ite (measurableSet_eq_fun htime (measurable_const (a := 0)))
      (hZ.comp measurable_snd) hW.ennreal_toNNReal
  convert he using 1
  funext p
  by_cases h : p.1.1 = 0
  · simp [h,h0]
  rw [ite_eq_right h]
  have hpos : 0 < p.1.1 := pos_of_ne_zero h
  have hx : ∃ i, p.1.1 ≤ S i p.1.2 := (hu p.1.2 p.1.1).imp fun _ h => h.le
  have hfind : Nat.find hx ≠ 0 := by
    intro hf
    have ht := Nat.find_spec hx
    rw [hf, hzero] at ht
    exact hpos.not_ge ht
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hfind
  have hl : S j p.1.2 < p.1.1 :=
    lt_of_not_ge (Nat.find_min hx (show j < Nat.find hx by omega))
  have hr : p.1.1 ≤ S (j+1) p.1.2 := by
    have hspec := Nat.find_spec hx
    rw [hj] at hspec
    exact hspec
  have eq : (⨆ i, W i p) = (v p.1.1 p.1.2 p.2 : ℝ≥0∞) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      unfold W segment
      split
      · next hi => rw [hv i _ _ _ hi.1 hi.2]
      · exact bot_le
    · refine le_iSup_of_le j ?_
      unfold W segment
      rw [ite_eq_left ⟨hl,hr⟩, hv j _ _ _ hl hr]
  rw [eq, ENNReal.toNNReal_coe]

end
end G17Closed.Conditional.Restart
