import CMPhysicalMark
import CMMarkArray

/-! Full input involution in physical units, including all mark
locations and the actual compensated and count array. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

open Unified.Local17.Zoom.Jump (markUnit mark_unit_pos)
variable {h : ℝ≥0}

def physicalEdit (a : Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :=
  act (actualBand a s hh x hc) (swapAt a h c)

theorem physical_inverse (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    Function.Involutive (physicalEdit a s hh x hc) := by
  have hf := (swapAt_law a s hh x hc).measurable
  apply act_inverse _ hf hf (swapAt_preserves a s hh x hc)
  intro p hp
  simp only [swapAt,actualMark_twice a (mark_unit_pos a hh) hc hp.2.2]

theorem physical_causal (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {ν : Measure Point} (ht : ν (actualBand a s hh x hc).carrier ≠ ∞) (t : ℝ≥0) :
    physicalEdit a s hh x hc (ν.restrict (seen t)) =
      (physicalEdit a s hh x hc ν).restrict (seen t) :=
  causal _ (swapAt_law a s hh x hc).measurable (fun _ => rfl) ht t

theorem physical_away (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ν : Measure Point) {S : Set Point} (hs : MeasurableSet S)
    (hd : ∀ p ∈ S, p.1 ≤ s ∨ s+h < p.1) :
    physicalEdit a s hh x hc ν S = ν S := by
  apply unchanged _ (swapAt_law a s hh x hc).measurable (swapAt_preserves a s hh x hc) ν hs
  apply Set.disjoint_left.mpr
  intro p hp h'
  have hx : p.1 ∈ calendar s h := h'.1
  rcases hd p hp with h1|h1
  · exact (lt_add_of_pos_right s (show 0 < h/4 by positivity)).not_ge (hx.1.trans h1)
  · exact h1.not_ge (hx.2.trans (add_le_add le_rfl
      (div_le_self (by positivity) (by norm_num))))

theorem physical_low (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {ν : Measure Point} {p : Point} (hp : first (actualBand a s hh x hc) p ν)
    (hl : rank a c (p.2.2 / markUnit a h) < 1/2) :
    let z := unrank a c (rank a c (p.2.2 / markUnit a h) + 1/2)
    p.2.2 / markUnit a h < z ∧ z ∈ Icc 1 c ∧
      ν = rest (actualBand a s hh x hc) ν + Measure.dirac p ∧
      physicalEdit a s hh x hc ν = rest (actualBand a s hh x hc) ν +
        Measure.dirac (p.1,p.2.1,markUnit a h * z) := by
  have hz : p.2.2 / markUnit a h ∈ Icc 1 c := hp.2.1.2.2
  obtain ⟨hlt,e⟩ := exchange_up a hc hz hl
  dsimp only
  rw [← e]
  refine ⟨hlt,exchange_in a hc hz,?_,act_one _ hp (swapAt_law a s hh x hc).measurable⟩
  rw [← chosen_single _ hp,split]

theorem physical_law (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    MeasurePreserving (physicalEdit a s hh x hc) (P.map D.N) (P.map D.N) := by
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  have hm : Measurable (physicalEdit a s hh x hc) := act_meas _ (swapAt_law a s hh x hc).measurable
  refine ⟨hm,?_⟩
  rw [Measure.map_map hm mn]
  ext S hs
  have e := integral_edit (actualBand a s hh x hc) D (swapAt_preserves a s hh x hc)
    (swapAt_law a s hh x hc) ((measurable_const (a:=(1:ℝ≥0∞))).indicator hs)
  rw [Measure.map_apply (hm.comp mn) hs,Measure.map_apply mn hs]
  change (∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) ((physicalEdit a s hh x hc ∘ D.N) ω) ∂P) =
    (∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) (D.N ω) ∂P) at e
  simp only [← indicator_comp_right,
    lintegral_indicator (mn hs),lintegral_indicator (mn (hm hs)),Function.comp_apply,
    lintegral_const,one_mul,Measure.restrict_apply_univ] at e
  exact e

theorem physical_array [F.IsComplete P] (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    ∃ (g : Measure Point → Data .all) (T : Data .all → Data .all), Measurable g ∧
      fullArray D .all =ᵐ[P] g ∘ D.N ∧ Function.Involutive T ∧
      MeasurePreserving T (P.map (fullArray D .all)) (P.map (fullArray D .all)) ∧
      ∀ᵐ ν ∂P.map D.N, T (g ν) = g (physicalEdit a s hh x hc ν) := by
  obtain ⟨g,mg,hg⟩ := encode_joint D
  obtain ⟨T,hi,ht,he⟩ := lift_symmetry D (physical_law D s hh x hc)
    (physical_inverse s hh x hc) mg hg
  exact ⟨g,T,mg,hg,hi,ht,he⟩

end DotCM.Gate
#check @DotCM.Gate.physical_inverse
#print axioms DotCM.Gate.physical_inverse
#check @DotCM.Gate.physical_causal
#print axioms DotCM.Gate.physical_causal
#check @DotCM.Gate.physical_away
#print axioms DotCM.Gate.physical_away
#check @DotCM.Gate.physical_low
#print axioms DotCM.Gate.physical_low
#check @DotCM.Gate.physical_law
#print axioms DotCM.Gate.physical_law
#check @DotCM.Gate.physical_array
#print axioms DotCM.Gate.physical_array
