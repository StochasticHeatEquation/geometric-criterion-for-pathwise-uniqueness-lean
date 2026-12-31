import DotLocalizedMean

/-! Actual joint cuts and transfer back to any given pair of regularized
solutions on the specified physical input. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {γ : ℝ}

theorem white_flow (W : WhiteNoise P F) (b : Regular 2)
    (h : RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b γ) ρ K f ∧ Flow ρ f ∧ MeanHeat ρ f ∧
      MeasurePreserving (whiteRecord W) P ρ ∧
      ∀ {Ξ : Type w} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous] (N : WhiteNoise Q G)
        (p : States) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
        WhitePath N b.val γ p.1 Y y → WhitePath N b.val γ p.2 X x →
        ∀ t, Q.map (fun ω => (Y t ω,X t ω)) = ρ.map (states f p t) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,_,src⟩ := white_regular_input.{w} b h
  obtain ⟨mp,ha⟩ := src W
  have hur (r : ℝ≥0) : MeasurePreserving (futureWhite W r) P ρ := by
    let V := Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)
    exact ⟨(white_future W r).1,
      (Measure.map_congr (white_record_shift W r).symm).trans (src V).1.map_eq⟩
  have hi (p : States) (r : ℝ≥0) :
      IndepFun (states f p r ∘ (whiteRecord W)) (futureWhite W r) P := by
    let A (i : Sheet .all) := (cell i).rectangle (r + startQ i.val) (r + stopQ i.val)
    have hc (i) (p) (hp : p ∈ (A i).carrier) : (r:ℝ) < p.1 :=
      lt_of_le_of_lt (NNReal.coe_le_coe.mpr
        (show r ≤ r + startQ i.val from le_self_add)) hp.1.1
    exact white_pair_indep W r A hc
      (((ha p.1).1.data.adapted r).prodMk ((ha p.2).1.data.adapted r))
  have flow : Flow ρ f := from_input hf.measurable hf.ordered mp hur hi
    (fun x r => (ha x).2.2.1 r)
  have hm : MeanHeat ρ f := by
    apply transport_mean (F:=F) mp hf.measurable
    intro μ
    exact ⟨_,(white_regularized_bounds (ha μ).1 (le_refl μ.mass)).1.heat⟩
  refine ⟨ρ,hρ,K,hK,f,hf,flow,hm,mp,?_⟩
  intro Ξ m' Q hQ G hG hG' N p Y X y x hy hx t
  obtain ⟨mp',ha'⟩ := src N
  rw [← mp'.map_eq,Measure.map_map (states_meas hf.measurable p t) mp'.measurable]
  apply Measure.map_congr
  filter_upwards [((ha' p.1).2.2.2.1 hy).1,((ha' p.2).2.2.2.1 hx).1] with z h1 h2
  exact Prod.ext (h1 t).symm (h2 t).symm

theorem marked_flow (D : Stable.MarkedPRM δ P F) (b : Regular δ.val)
    (h : RootAux.Admissible δ.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b γ) ρ K f ∧ Flow ρ f ∧ MeanHeat ρ f ∧
      MeasurePreserving (fullArray D .all) P ρ ∧
      ∀ {Ξ : Type w} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous] (N : Stable.MarkedPRM δ Q G)
        (p : States) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
        MarkedPath N b.val γ p.1 Y y → MarkedPath N b.val γ p.2 X x →
        ∀ t, Q.map (fun ω => (Y t ω,X t ω)) = ρ.map (states f p t) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,_,src⟩ := marked_regular_input.{w} δ b h
  obtain ⟨mp,ha⟩ := src D
  have hur (r : ℝ≥0) : MeasurePreserving (futureArray D r) P ρ := by
    let V := Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)
    exact ⟨futureArray_meas_filtered D r,
      (Measure.map_congr (marked_record_shift D r).symm).trans (src V).1.map_eq⟩
  have hi (p : States) (r : ℝ≥0) :
      IndepFun (states f p r ∘ (fullArray D .all)) (futureArray D r) P := by
    exact marked_pair_indep D r
      (((ha p.1).2.1 r).prodMk ((ha p.2).2.1 r))
  have flow : Flow ρ f := from_input hf.measurable hf.ordered mp hur hi
    (fun x r => (ha x).2.2.1 r)
  have hm : MeanHeat ρ f := by
    apply transport_mean (F:=F) mp hf.measurable
    intro μ
    exact ⟨_,(marked_regularized_bounds (ha μ).1 (le_refl μ.mass)).1.heat⟩
  refine ⟨ρ,hρ,K,hK,f,hf,flow,hm,mp,?_⟩
  intro Ξ m' Q hQ G hG hG' N p Y X y x hy hx t
  obtain ⟨mp',ha'⟩ := src N
  rw [← mp'.map_eq,Measure.map_map (states_meas hf.measurable p t) mp'.measurable]
  apply Measure.map_congr
  filter_upwards [((ha' p.1).2.2.2.1 hy).1,((ha' p.2).2.2.2.1 hx).1] with z h1 h2
  exact Prod.ext (h1 t).symm (h2 t).symm

end DotIntegrals.Localized
end
