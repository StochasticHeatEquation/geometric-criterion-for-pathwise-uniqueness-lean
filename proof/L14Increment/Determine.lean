import L14Increment.BothLaws
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

namespace Restricted
open Unified.Couple Unified.Couple.JumpBoxes
variable {M L : Measure Point}

def place (M : Measure Point) (n : ℕ) : Measure JumpBoxes.Space :=
  (M.restrict (box n)).map JumpBoxes.embed

theorem mass (M : Measure Point) (n : ℕ) : place M n univ = M (box n) := by
  rw [place,Measure.map_apply meas_embed .univ,preimage_univ,Measure.restrict_apply .univ,
    univ_inter]

theorem agree (e : ∀ i, M (jumpCell a i).carrier = L (jumpCell a i).carrier)
    (n : ℕ) (hf : M (box n) ≠ ∞) (S : Set JumpBoxes.Space) (hS : MeasurableSet S) :
    place M n S = place L n S := by
  have he := e (n,n,n,n)
  rw [full_box] at he
  have fm : IsFiniteMeasure (place M n) := ⟨by rw [mass]; exact lt_top_iff_ne_top.mpr hf⟩
  have fl : IsFiniteMeasure (place L n) := ⟨by rw [mass,← he]; exact lt_top_iff_ne_top.mpr hf⟩
  induction S,hS using MeasurableSpace.induction_on_inter gen_orthants pi_orthants with
  | empty => simp
  | basic S hS =>
    obtain ⟨T,hT,U,⟨V,hV,W,hW,rfl⟩,rfl⟩ := hS
    obtain ⟨t,ht⟩ := mem_iUnion.mp hT
    obtain ⟨x,hx⟩ := mem_iUnion.mp hV
    obtain ⟨z,hz⟩ := mem_iUnion.mp hW
    rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hx,mem_singleton_iff.mp hz]
    change place M n (JumpBoxes.lower (t,x,z)) = place L n (JumpBoxes.lower (t,x,z))
    simp only [place,Measure.map_apply meas_embed (meas_lower _),
      Measure.restrict_apply (meas_embed (meas_lower _)),inter_comm _ (box n)]
    exact e (n,t,x,z)
  | compl S hS ih =>
    rw [measure_compl hS (measure_ne_top _ _),measure_compl hS (measure_ne_top _ _),mass,mass,he,ih]
  | iUnion s hd hm ih =>
    rw [measure_iUnion hd hm,measure_iUnion hd hm]
    exact tsum_congr ih

theorem determine (e : ∀ i, M (jumpCell a i).carrier = L (jumpCell a i).carrier)
    (hf : ∀ n, M (box n) ≠ ∞) (hm : ∀ᵐ p ∂M, p ∈ ⋃ n, box n)
    (hl : ∀ᵐ p ∂L, p ∈ ⋃ n, box n) : M = L := by
  ext S hS
  let back : JumpBoxes.Space → Point := fun z => (z.1.toNNReal,z.2)
  have hb : Measurable back := measurable_fst.real_toNNReal.prodMk measurable_snd
  have he : JumpBoxes.embed ⁻¹' (back ⁻¹' S) = S := by
    ext p
    simp only [mem_preimage,JumpBoxes.embed,back,Real.toNNReal_coe,Prod.mk.eta]
  have h (n : ℕ) : M (S ∩ box n) = L (S ∩ box n) := by
    have hh := agree e n (hf n) _ (hb hS)
    simp only [place,Measure.map_apply meas_embed (hb hS),Measure.restrict_apply hS,he] at hh
    exact hh
  have hmono : Monotone (fun n => S ∩ box n) :=
    fun _ _ h => inter_subset_inter_right _ (mono_box h)
  have eq (R : Measure Point) (hr : ∀ᵐ p ∂R, p ∈ ⋃ n, box n) :
      (⨆ n, R (S ∩ box n)) = R S := by
    rw [← hmono.measure_iUnion,← inter_iUnion]
    exact measure_congr (hr.mono fun p hp => and_iff_left hp)
  rw [← eq M hm,← eq L hl]
  exact iSup_congr h

end Restricted

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Restricted.mass
#print axioms SHEUnified.L14Increment.Restricted.agree
#print axioms SHEUnified.L14Increment.Restricted.determine
