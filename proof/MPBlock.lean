import MPPast
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 600000

open SheTheorem Unified.Couple.Lip
open OrderChain.Rank (H)
open scoped AnyRank.Stability

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

lemma block (s t : ℝ≥0) {a : Ω × ℝ → ℝ}
    (ha : Measurable[(F s).prod (borel ℝ)] a) :
    PredictableField F (fun u ω y => (Ioc s t).indicator (fun _ => a (ω,y)) u) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let S := {p : (ℝ≥0 × Ω) × ℝ | p.1.1 ∈ Ioc s t}
  have ms : MeasurableSet S := by
    convert measurable_fst (β:=ℝ) (measurableSet_predictable_Ioc_prod (𝓕:=F) s t MeasurableSet.univ) using 1
    ext p
    simp [S]
  have mw : @Measurable S Ω _ (F s) (fun p => p.val.1.2) := by
    intro A hA
    have hx : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ | p.1 ∈ Ioc s t ×ˢ A} := measurable_fst (β:=ℝ) (measurableSet_predictable_Ioc_prod (𝓕:=F) s t hA)
    have he : (fun p : S => p.val.1.2) ⁻¹' A =
        (fun p : S => p.val.1) ⁻¹' (Ioc s t ×ˢ A) := by
      ext p
      simp [show p.val.1.1 ∈ Ioc s t from p.property]
    rw [he]
    exact measurable_subtypeVal hx
  have ma : Measurable (fun p : S => a (p.val.1.2,p.val.2)) := by
    let : MeasurableSpace Ω := F s
    exact ha.comp (mw.prodMk measurable_subtypeVal.snd)
  intro A hA
  have hh := ms.subtype_image (ma hA)
  by_cases hz : 0 ∈ A
  · convert hh.union ms.compl using 1
    ext p
    by_cases h : p.1.1 ∈ Ioc s t <;> simp [S, h, hz, Set.indicator, -mem_Ioc]
  convert hh using 1
  ext p
  by_cases h : p.1.1 ∈ Ioc s t <;> simp [S, h, hz, Set.indicator, -mem_Ioc]

#print axioms block