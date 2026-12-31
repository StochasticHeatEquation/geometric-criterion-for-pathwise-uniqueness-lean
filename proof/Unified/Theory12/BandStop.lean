import Unified.Theory12.CommonGrid

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {D : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} {δ : ℝ}

def bandCheck (D : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (δ : ℝ) (q : ℝ≥0) (ω : Ω) :
    WithTop ℝ≥0 := if a < q ∧ D q ω ∉ Icc 0 δ then ↑q else ⊤

def bandStop (D : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (δ : ℝ) (ω : Ω) :=
  ⨅ i, bandCheck D a δ (denseSeq ℝ≥0 i) ω

theorem band_stop [F.IsRightContinuous] (h : Adapted F D) (a : ℝ≥0) (δ : ℝ) :
    IsStoppingTime F (bandStop D a δ) := by
  apply IsStoppingTime.iInf
  intro i t
  let q := denseSeq ℝ≥0 i
  change MeasurableSet[F t] {ω | bandCheck D a δ q ω ≤ ↑t}
  by_cases ht : q ≤ t
  · by_cases ha : a < q
    · have he : {ω | bandCheck D a δ q ω ≤ ↑t} = {ω | D q ω ∈ Icc 0 δ}ᶜ := by
        ext ω
        change bandCheck D a δ q ω ≤ ↑t ↔ D q ω ∉ Icc 0 δ
        simp only [bandCheck,ha,true_and]
        split
        · exact iff_of_true (WithTop.coe_le_coe.mpr ht) (by assumption)
        · exact iff_of_false (WithTop.not_top_le_coe _) (by assumption)
      rw [he]
      exact ((h q).mono (F.mono ht) le_rfl measurableSet_Icc).compl
    · simp [bandCheck,ha]
  · rw [show {ω | bandCheck D a δ q ω ≤ ↑t} = ∅ by
      ext ω
      change bandCheck D a δ q ω ≤ ↑t ↔ False
      unfold bandCheck
      split
      · exact iff_of_false (fun hh => ht (WithTop.coe_le_coe.mp hh)) id
      · exact iff_of_false (WithTop.not_top_le_coe _) id]
    simp

omit m in
theorem band_stop_inside (hc : ∀ ω, Continuous (fun r => D r ω))
    {s : ℝ≥0} {ω : Ω} (ha : a < s)
    (hs : (s : WithTop ℝ≥0) ≤ bandStop D a δ ω) : D s ω ∈ Icc 0 δ := by
  have h0 : s ≠ 0 := (bot_le.trans_lt ha).ne'
  apply isClosed_Icc.mem_of_tendsto ((hc ω).continuousAt.tendsto.comp (near_limit h0))
  filter_upwards [(near_limit h0).eventually (lt_mem_nhds ha)] with n hn
  by_contra hh
  have hh' := hs.trans (iInf_le (fun i => bandCheck D a δ (denseSeq ℝ≥0 i) ω)
    (nearIndex n s))
  dsimp only [Function.comp_apply] at hh
  rw [bandCheck,ite_eq_left (And.intro hn hh)] at hh'
  exact (near_spec n h0).1.not_ge (WithTop.coe_le_coe.mp hh')

omit m in
theorem band_stop_late {ω : Ω} (h : ∀ r ∈ Ioc a b, D r ω ∈ Icc 0 δ) :
    (b : WithTop ℝ≥0) ≤ bandStop D a δ ω := by
  apply le_iInf
  intro i
  unfold bandCheck
  split
  · rename_i he
    exact WithTop.coe_le_coe.mpr (le_of_not_ge fun hh => he.2 (h _ ⟨he.1,hh⟩))
  · exact le_top

end Unified.Theory12
