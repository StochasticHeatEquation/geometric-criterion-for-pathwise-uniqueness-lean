import Unified.BridgeCompensated

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {g f : Ω × Point → ℝ}

theorem process_centered (D : MarkedPRM a P F) (h : MarkedPredictable F g)
    (hf : MemLp g 2 (P.prod (intensity a))) (t : ℝ≥0) :
    (∫ ω, D.process h hf t ω ∂P) = 0 := by
  have he := (D.process_martingale h hf).setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le)
    MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,integral_congr_ae (D.process_zero h hf)] at he
  simpa using he.symm

theorem window_mean (D : MarkedPRM a P F) (h : SimpleWindow a F g) (t : ℝ≥0) :
    Integrable (D.value g t) P ∧ (∫ ω, D.value g t ω ∂P) = 0 :=
  ⟨((D.process_martingale h.pred h.square).integrable t).congr (D.value_ae h t).symm,
    (integral_congr_ae (D.value_ae h t)).trans (process_centered D h.pred h.square t)⟩

omit m in
theorem trunc_mono (a : Index) (g : Ω × Point → ℝ) (z : Ω × Point) :
    Monotone (fun n => |trunc (exhaustion a) Nat.cast g n z|) := by
  intro i j hij
  by_cases hi : z.2 ∈ (exhaustion a i).carrier
  · have hj : z.2 ∈ (exhaustion a j).carrier := monotone_spanningSets _ hij hi
    simp only [trunc,indicator_of_mem hi,indicator_of_mem hj,abs_eq_max_neg]
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hi' : (0:ℝ) ≤ i := by positivity
    grind
  · simp only [trunc,indicator_of_notMem hi,abs_zero,abs_nonneg]

theorem budget_mono (D : MarkedPRM a P F) (hf : SimpleWindow a F f)
    (hg : SimpleWindow a F g) (hle : ∀ z, |f z| ≤ |g z|) :
    ∀ᵐ ω ∂P, D.rawBudget f ω ≤ D.rawBudget g ω := by
  obtain ⟨A,hA⟩ := hf.support
  obtain ⟨B,hB⟩ := hf.bounded
  obtain ⟨C,hC⟩ := hg.support
  obtain ⟨E,hE⟩ := hg.bounded
  filter_upwards [MarkedPRM.CountProof.N_fin D A,MarkedPRM.CountProof.N_fin D C] with ω hp hq
  have hi (N : Measure Point) (h₁ : N A.carrier ≠ ∞) (h₂ : N C.carrier ≠ ∞) :
      (∫ p, |f (ω,p)| ∂N) ≤ ∫ p, |g (ω,p)| ∂N :=
    integral_mono (MarkedPRM.finite_section A hf.pred hB hA ω h₁).abs
      (MarkedPRM.finite_section C hg.pred hE hC ω h₂).abs (fun p => hle (ω,p))
  exact add_le_add (hi _ hp hq) (hi _ A.finite C.finite)

end Unified.Theory09
