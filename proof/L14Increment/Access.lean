import L14Increment.Sources
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200
/- This file adapts the local pi-system proof in Unified.CoupleJumpCode to
   a restricted point measure. A restricted measure need not be a PRM. -/
namespace Restricted
open Unified.Couple Unified.Couple.JumpBoxes
variable {N : Ω → Measure Point}

/-- Conditions valid for a real PRM restricted to a measurable time cut.
Local finiteness, support, and the countable family are separate hypotheses. -/
structure Access (a : Stable.Index) (P : Measure Ω) (H : MeasurableSpace Ω)
    (N : Ω → Measure Point) : Prop where
  finite : ∀ n, ∀ᵐ ω ∂P, N ω (box n) ≠ ∞
  span : ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, p ∈ ⋃ n, box n
  cell : ∀ i, Measurable[aug P H] (fun ω => N ω (jumpCell a i).carrier)

omit [IsProbabilityMeasure P] in
lemma congr_ae {Ω : Type*} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [MeasurableSpace E] {f g : Ω → E}
    (hf : Measurable[aug P H] f) (he : f =ᵐ[P] g) : Measurable[aug P H] g := by
  intro S hS
  obtain ⟨T,hT,ht⟩ := hf hS
  refine ⟨T,hT,?_⟩
  filter_upwards [ht,he] with ω hw hew
  simpa only [mem_preimage,hew] using hw

lemma full_box (a : Index) (n : ℕ) :
    (jumpCell a (n,n,n,n)).carrier = box n := by
  change box n ∩ JumpBoxes.embed ⁻¹' JumpBoxes.lower (n,n,n) = box n
  apply inter_eq_self_of_subset_left
  intro p hp
  change (p.1:ℝ) ≤ ((n:ℚ):ℝ) ∧ p.2.1 ≤ ((n:ℚ):ℝ) ∧ p.2.2 ≤ ((n:ℚ):ℝ)
  exact ⟨by exact_mod_cast hp.1.2,by exact_mod_cast hp.2.1.2,by exact_mod_cast hp.2.2.2⟩

def localized (N : Ω → Measure Point) (n : ℕ) (ω : Ω) : Measure JumpBoxes.Space := ((N ω).restrict (box n)).map JumpBoxes.embed

omit m in
private lemma total (n : ℕ) (ω : Ω) : localized N n ω univ = N ω (box n) := by
  rw [localized,Measure.map_apply meas_embed .univ,preimage_univ,Measure.restrict_apply .univ,
    univ_inter]

variable (d : Access a P H N)
include d
omit [IsProbabilityMeasure P]

lemma meas_localized (n : ℕ) (S : Set JumpBoxes.Space) (hS : MeasurableSet S) :
    Measurable[aug P H] (fun ω => localized N n ω S) := by
  induction S,hS using MeasurableSpace.induction_on_inter gen_orthants pi_orthants with
  | empty => simp
  | basic S hS =>
    obtain ⟨T,hT,U,⟨V,hV,W,hW,rfl⟩,rfl⟩ := hS
    obtain ⟨t,ht⟩ := mem_iUnion.mp hT
    obtain ⟨x,hx⟩ := mem_iUnion.mp hV
    obtain ⟨z,hz⟩ := mem_iUnion.mp hW
    rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hx,mem_singleton_iff.mp hz]
    change Measurable[aug P H] (fun ω => localized N n ω (JumpBoxes.lower (t,x,z)))
    simp only [localized,Measure.map_apply meas_embed (meas_lower _),
      Measure.restrict_apply (meas_embed (meas_lower _)),inter_comm _ (box n)]
    exact d.cell (n,t,x,z)
  | compl S hS ih =>
    have hu := d.cell (n,n,n,n)
    rw [full_box] at hu
    apply congr_ae (hu.sub ih)
    filter_upwards [d.finite n] with ω hw
    have hfin : IsFiniteMeasure (localized N n ω) :=
      ⟨by rw [total]; exact lt_top_iff_ne_top.mpr hw⟩
    rw [measure_compl hS (measure_ne_top _ _),total]
    rfl
  | iUnion s hd hm ih =>
    have hi (ω) := measure_iUnion (μ:=localized N n ω) hd hm
    simp_rw [hi]
    let := aug P H
    exact Measurable.tsum ih


private lemma section_eval (n : ℕ) {S : Set Point} (hS : MeasurableSet S) :
    Measurable[aug P H] (fun ω => N ω (S ∩ box n)) := by
  let back : JumpBoxes.Space → Point := fun z => (z.1.toNNReal,z.2)
  have hb : Measurable back := measurable_fst.real_toNNReal.prodMk measurable_snd
  have hh := meas_localized d n _ (hb hS)
  have he : JumpBoxes.embed ⁻¹' (back ⁻¹' S) = S := by
    ext p
    simp only [mem_preimage,JumpBoxes.embed,back,Real.toNNReal_coe,Prod.mk.eta]
  simp only [localized,Measure.map_apply meas_embed (hb hS),
    Measure.restrict_apply hS,he] at hh
  exact hh

theorem meas_eval {S : Set Point} (hS : MeasurableSet S) :
    Measurable[aug P H] (fun ω => N ω S) := by
  have hm : Measurable[aug P H] (fun ω => ⨆ n, N ω (S ∩ box n)) := by
    have hi := fun n => section_eval d n hS
    let := aug P H
    exact Measurable.iSup hi
  apply congr_ae hm
  filter_upwards [d.span] with ω hw
  have hmono : Monotone (fun n => S ∩ box n) :=
    fun _ _ h => inter_subset_inter_right _ (mono_box h)
  rw [← hmono.measure_iUnion,← inter_iUnion]
  exact measure_congr (hw.mono fun p hp => and_iff_left hp)


end Restricted

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Restricted.full_box
#print axioms SHEUnified.L14Increment.Restricted.meas_eval
