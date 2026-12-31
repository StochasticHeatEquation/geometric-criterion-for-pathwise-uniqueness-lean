import Unified.Theory09.RawProduct
import Unified.Theory09.Marks

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {σ : Ω → WithTop ℝ≥0} {g f : Ω × Point → ℝ}

theorem band_mul (hf : SimpleWindow a F f) (hg : SimpleWindow a F g) :
    SimpleWindow a F (fun p => f p * g p) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  obtain ⟨W,hW⟩ := hf.support
  refine ⟨Measurable.mul hf.pred hg.pred,⟨A*B,fun z => ?_⟩,W,fun z hz => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA z))
  · rw [hW _ hz,zero_mul]

theorem band_sections (D : MarkedPRM a P F) (hf : SimpleWindow a F f) :
    ∀ᵐ ω ∂P, Integrable (fun p => f (ω,p)) (D.N ω) ∧
      Integrable (fun p => f (ω,p)) (intensity a) := by
  obtain ⟨W,hW⟩ := hf.support
  obtain ⟨B,hB⟩ := hf.bounded
  filter_upwards [MarkedPRM.CountProof.N_fin D W] with ω h
  exact ⟨MarkedPRM.finite_section W hf.pred hB hW ω h,
    MarkedPRM.finite_section W hf.pred hB hW ω W.finite⟩

theorem band_square (D : MarkedPRM a P F) (hf : SimpleWindow a F f) (T : ℝ≥0) :
    MemLp (D.value f T) 2 P ∧
    (∫ ω, D.value f T ω ^ 2 ∂P) =
      ∫ z in untilSet (fun _ => (T : WithTop ℝ≥0)), f z ^ 2 ∂P.prod (intensity a) := by
  constructor
  · refine MemLp.ae_eq ((D.value_ae hf T).trans (D.process_ae hf.pred hf.square T)).symm ?_
    exact Lp.memLp _
  · exact (integral_congr_ae ((D.value_ae hf T).mono fun ω h => congrArg (· ^ 2) h)).trans
      (D.process_isometry hf.pred hf.square T)

private theorem cross_sub {α : Type*} [MeasurableSpace α] {Q : Measure α}
    {X Y : α → ℝ} (hx : MemLp X 2 Q) (hy : MemLp Y 2 Q) :
    (∫ p, (X p-Y p)^2 ∂Q) = (∫ p, X p ^ 2 ∂Q) + (∫ p, Y p ^ 2 ∂Q) -
      2 * (∫ p, X p * Y p ∂Q) := by
  have hi : Integrable (fun p => X p * Y p) Q := hx.integrable_mul hy
  erw [← integral_const_mul,← integral_add hx.integrable_sq hy.integrable_sq,
    ← integral_sub (hx.integrable_sq.add hy.integrable_sq) (hi.const_mul _)]
  exact integral_congr_ae (.of_forall fun p => by simp only [Pi.add_apply]; ring)

theorem band_cross (D : MarkedPRM a P F) (hf : SimpleWindow a F f)
    (hg : SimpleWindow a F g) (T : ℝ≥0) :
    Integrable (fun ω => D.value f T ω * D.value g T ω) P ∧
    (∫ ω, D.value f T ω * D.value g T ω ∂P) =
      ∫ z in untilSet (fun _ => (T : WithTop ℝ≥0)), f z * g z ∂P.prod (intensity a) := by
  obtain ⟨hi,he⟩ := band_square D hf T
  obtain ⟨hj,hd⟩ := band_square D hg T
  refine ⟨hi.integrable_mul hj,?_⟩
  have hs := (band_square D (hf.sub hg) T).2
  have hu : (∫ ω, D.value (f-g) T ω ^ 2 ∂P) =
      ∫ ω, (D.value f T ω - D.value g T ω)^2 ∂P :=
    integral_congr_ae ((D.value_sub hf hg).mono fun ω h => congrArg (· ^ 2) (h T))
  rw [hu,cross_sub hi hj,he,hd] at hs
  simp only [Pi.sub_apply] at hs
  rw [cross_sub (hf.square.restrict _) (hg.square.restrict _)] at hs
  linarith

end Unified.Theory09
