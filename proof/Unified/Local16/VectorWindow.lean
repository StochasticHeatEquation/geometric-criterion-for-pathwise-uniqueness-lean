import Unified.Local16.VectorGate

/-! Finite-window truncations retain the direction of each vector.
Their scalar norms form a BridgeApprox approximation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

def thin (a : Index) (H : Ω × Point → E) (n : ℕ) :=
  {z | z.2 ∈ (exhaustion a n).carrier ∧ ‖H z‖ ≤ (n:ℝ)}.indicator H

omit [SecondCountableTopology E] in
theorem thin_pred (a : Index) (h : Pred F H) (n : ℕ) : Pred F (thin a H n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
  have hp : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1.1,p.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  unfold Pred at h ⊢
  exact h.indicator ((hp (exhaustion a n).measurable).inter
    (measurableSet_le h.norm measurable_const))

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem thin_cases (a : Index) (H : Ω × Point → E) (n : ℕ) (z) :
    thin a H n z = H z ∨ thin a H n z = 0 := by
  unfold thin indicator
  split <;> simp

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem thin_diff (a : Index) (H : Ω × Point → E) (n k : ℕ) (z) :
    ‖(thin a H n - thin a H k) z‖ ≤ |‖thin a H n z‖ - ‖thin a H k z‖| := by
  rcases thin_cases a H n z with e|e <;> rcases thin_cases a H k z with f|f <;>
    simp [e,f]

omit [SecondCountableTopology E] in
theorem thin_approx (a : Index) (h : Pred F H) :
    Approx a F (fun z => ‖H z‖) (fun n z => ‖thin a H n z‖) := by
  constructor
  · intro n
    have hp : MarkedPredictable F (fun z => ‖thin a H n z‖) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact Measurable.norm (thin_pred a h n)
    refine ⟨hp,⟨n,?_⟩,exhaustion a n,?_⟩
    · intro z
      by_cases hz : z.2 ∈ (exhaustion a n).carrier ∧ ‖H z‖ ≤ (n:ℝ)
      · simp [thin,hz.1,hz.2]
      · simp [thin,hz]
    · intro z hz
      simp [thin,hz]
  · intro n z
    rcases thin_cases a H n z with e|e <;> simp [e]
  · intro z
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ n, spanningSets (intensity a) n by simp)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ‖H z‖)] with k hk hu
    have he : z.2 ∈ (exhaustion a k).carrier := monotone_spanningSets _ hk hn
    simp [thin,he,show ‖H z‖ ≤ (k:ℝ) from hu]

end Unified.Local16.Vector
