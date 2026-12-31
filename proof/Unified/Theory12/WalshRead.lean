import Unified.MildFubiniSections
import Unified.Theory12.Conv

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

abbrev planeNoise (P : Measure Ω) := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))

/-- An L² reading, with the space-time integrand written in physical coordinates.
The equality of random variables only needs to hold almost surely. -/
def Reads (W : WhiteNoise P F) (X : Ω → ℝ) (H : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∃ a : (elementarySubspace P F).topologicalClosure,
    X =ᵐ[P] closureIntegral W a ∧ H =ᵐ[planeNoise P] a.val

variable {W : WhiteNoise P F} {X Y : Ω → ℝ} {H G : ℝ × Ω × ℝ → ℝ}

theorem reads_predictable {f : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F f) (hi : MemLp (zeroExtendField f) 2 (planeNoise P)) :
    Reads W (predictableIntegral W h hi) (zeroExtendField f) :=
  ⟨⟨hi.toLp _, h.mem_closure hi⟩,EventuallyEq.rfl,hi.coeFn_toLp.symm⟩

theorem reads_unique (hx : Reads W X H) (hy : Reads W Y H) : X =ᵐ[P] Y := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hy
  have he : a = b := Subtype.ext (Lp.ext (ha'.symm.trans hb'))
  rw [he] at ha
  exact ha.trans hb.symm

theorem reads_congr (h : Reads W X H) (hx : Y =ᵐ[P] X) (hh : G =ᵐ[planeNoise P] H) :
    Reads W Y G := by
  obtain ⟨a,h₁,h₂⟩ := h
  exact ⟨a,hx.trans h₁,hh.trans h₂⟩

theorem reads_L2 (h : Reads W X H) : MemLp H 2 (planeNoise P) := by
  obtain ⟨a,_,ha⟩ := h
  exact (Lp.memLp a.val).ae_eq ha.symm

theorem reads_zero (W : WhiteNoise P F) : Reads W (fun _ => 0) (fun _ => 0) := by
  refine ⟨0, ?_, ?_⟩
  · rw [map_zero]
    exact (Lp.coeFn_zero _ _ _).symm
  · exact (Lp.coeFn_zero _ _ _).symm

theorem reads_add (hx : Reads W X H) (hy : Reads W Y G) :
    Reads W (fun ω => X ω + Y ω) (fun z => H z + G z) := by
  obtain ⟨a,h₁,h₂⟩ := hx
  obtain ⟨b,h₃,h₄⟩ := hy
  refine ⟨a+b,?_,?_⟩
  · rw [map_add]
    exact (h₁.add h₃).trans (Lp.coeFn_add _ _).symm
  · exact (h₂.add h₄).trans (Lp.coeFn_add _ _).symm

theorem reads_scale (c : ℝ) (h : Reads W X H) :
    Reads W (fun ω => c * X ω) (fun z => c * H z) := by
  obtain ⟨a,h₁,h₂⟩ := h
  refine ⟨c • a,?_,?_⟩
  · rw [map_smul]
    exact (h₁.const_smul c).trans (Lp.coeFn_smul _ _).symm
  · exact (h₂.const_smul c).trans (Lp.coeFn_smul _ _).symm

theorem reads_sum {ι : Type*} (s : Finset ι)
    (X : ι → Ω → ℝ) (H : ι → ℝ × Ω × ℝ → ℝ) (h : ∀ i, Reads W (X i) (H i)) :
    Reads W (fun ω => ∑ i ∈ s, X i ω) (fun z => ∑ i ∈ s, H i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reads_zero W
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact reads_add (h i) ih

theorem reads_integral {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {X : Z → Ω → ℝ} {H : Z → ℝ × Ω × ℝ → ℝ}
    (h : ∀ t, Reads W (X t) (H t))
    (hx : Measurable (Function.uncurry X)) (hh : Measurable (Function.uncurry H))
    (hg : MemLp G 2 (planeNoise P))
    (hb : ∀ᵐ t ∂ν, ∀ᵐ z ∂planeNoise P, ‖H t z‖ ≤ ‖G z‖) :
    Reads W (fun ω => ∫ t, X t ω ∂ν) (fun z => ∫ t, H t z ∂ν) := by
  let K := (elementarySubspace P F).topologicalClosure
  choose A hA hB using h
  have hi : ∀ t, MemLp (H t) 2 (planeNoise P) := fun t => (Lp.memLp (A t).val).ae_eq (hB t).symm
  have hm : StronglyMeasurable (fun t => (A t).val) := by
    have eq : (fun t => (A t).val) = fun t => (hi t).toLp _ :=
      funext fun t => Lp.ext ((hB t).symm.trans (hi t).coeFn_toLp.symm)
    rw [eq]
    exact Parametric.sections hh hi
  have hs : StronglyMeasurable A := by
    have hp := K.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable hm
    convert hp using 1
    exact funext fun t => (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A t)).symm
  have ha : Integrable A ν := by
    refine (integrable_const ‖hg.toLp _‖).mono' hs.aestronglyMeasurable ?_
    filter_upwards [hb] with t ht
    change ‖(A t).val‖ ≤ _
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hB t, hg.coeFn_toLp, ht] with z he hf hz
    rwa [← he,hf]
  refine ⟨∫ t, A t ∂ν,?_,?_⟩
  · have hx' := Parametric.integral_ae ((closureIntegral W).toContinuousLinearMap.integrable_comp ha)
      hx hA
    rw [← (closureIntegral W).integral_comp_comm]
    exact hx'
  · have hh' := Parametric.integral_ae (K.subtypeL.integrable_comp ha) hh hB
    rw [K.subtypeL.integral_comp_comm ha] at hh'
    exact hh'

end Unified.Theory12
