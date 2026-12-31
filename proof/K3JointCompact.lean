import K3ReadOne
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
local instance : MeasurableSpace One := borel _
local instance : BorelSpace One := ⟨rfl⟩
variable {Ω : Type*} [m : MeasurableSpace Ω]

local instance : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
abbrev Code := (ℕ → One) × ℝ
def encode (g : ℝ → ℝ) : Code :=
  (fun n => read ((box n).indicator g),mass128 g)
theorem encode_meas {g : Ω → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun w => encode (g w)) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro n
    apply read_meas
    have h : MeasurableSet (box n) := measurableSet_Icc
    convert hg.indicator (measurable_snd h) using 1
    ext p
    by_cases hp : p.2 ∈ box n
    · have hp' : p ∈ Prod.snd ⁻¹' box n := hp
      simp [Function.uncurry,hp,hp']
    have hp' : p ∉ Prod.snd ⁻¹' box n := hp
    simp [Function.uncurry,hp,hp']
  have h := ((continuous_heatKernel (by norm_num : (0:ℝ) < 128)).measurable.comp
    (measurable_snd (α:=Ω))).mul hg
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem joint_compact (P : Measure Ω) [IsProbabilityMeasure P] {g : Fin 2 → Ω → ℝ → ℝ}
    (mg : ∀ i, Measurable (Function.uncurry (g i))) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (A : Set (ℝ → ℝ)) (M : ℝ) (E : Set Ω), 0 ≤ M ∧ MeasurableSet E ∧ P Eᶜ ≤ ε ∧
      localCompact A ∧ (∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M) ∧
      ∀ i w, w ∈ E → Integrable (g i w) → 0 ≤ᵐ[volume] g i w → g i w ∈ A := by
  letI : BorelSpace Code := by infer_instance
  letI : SecondCountableTopology Code := by infer_instance
  let G : Ω → Fin 2 → Code := fun w i => encode (g i w)
  have mG : Measurable G := measurable_pi_lambda fun i => encode_meas (mg i)
  obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=P.map G)) ε he
  have hs := hb (P.map G) (mem_singleton _)
  rw [Measure.map_apply mG hK.measurableSet.compl] at hs
  let C : Set Code := ⋃ i : Fin 2, (fun z : Fin 2 → Code => z i) '' K
  have cc : IsCompact C := isCompact_iUnion fun i => hK.image (continuous_apply i)
  obtain ⟨b,h⟩ := (cc.image continuous_snd).bddAbove
  let A := {a : ℝ → ℝ | Integrable a ∧ 0 ≤ᵐ[volume] a ∧ encode a ∈ C}
  refine ⟨A,|b|,G ⁻¹' K,abs_nonneg _,mG hK.measurableSet,hs,?_,?_,?_⟩
  · intro n
    refine (cc.image ((continuous_apply n).comp continuous_fst)).totallyBounded.subset ?_
    rintro v ⟨_,⟨a,ha,rfl⟩,hv⟩
    refine ⟨encode a,ha.2.2,?_⟩
    apply Lp.ext
    exact (read_ae (ha.1.indicator measurableSet_Icc)).trans hv.symm
  · intro a ha
    exact ⟨ha.1,ha.2.1,(h (show mass128 a ∈ Prod.snd '' C from
      ⟨encode a,ha.2.2,rfl⟩)).trans (le_abs_self b)⟩
  intro i w hw iw nw
  exact ⟨iw,nw,mem_iUnion.mpr ⟨i,G w,hw,rfl⟩⟩
#print axioms encode_meas
#print axioms joint_compact
end SHEUnified.K3.Fixed