import DotBias6.Low

/-! The sample spaces, laws and filtrations are allowed to vary with n. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

theorem maximal_mass_tendsto {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} {P : ∀ n, Measure (Ω n)}
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hF : ∀ n, (F n).IsComplete (P n)] [hR : ∀ n, (F n).IsRightContinuous]
    {Z : ∀ n, ℝ≥0 → Ω n → ℝ} {k d : ℕ → ℝ} {G ε : ℝ} {T : ℝ≥0}
    (hm : ∀ n, Martingale (Z n) (F n) (P n))
    (hn : ∀ n, ∀ᵐ ω ∂P n, ∀ t, 0 ≤ Z n t ω)
    (hc : ∀ n, ∀ᵐ ω ∂P n, IsCadlag (fun t => Z n t ω))
    (h0 : ∀ n, ∀ᵐ ω ∂P n, Z n 0 ω = 1)
    (hG : ∀ n, (∫ ω, min (k n) (log (Z n T ω)) ∂law (P n) (Z n) T) < G)
    (hk : Tendsto k atTop atTop) (hd : ∀ n, 0 < d n)
    (hd0 : Tendsto d atTop (𝓝 0)) (he : 0 < ε) :
    Tendsto (fun n => (law (P n) (Z n) T).real
      {ω | ∃ t ≤ T, ε < d n * Z n t ω}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg,?_⟩
  intro δ hδ
  obtain ⟨l,hl⟩ := exists_gt (max 0 ((G + 1 / exp 1) / δ))
  obtain ⟨hl₀,hl'⟩ := max_lt_iff.mp hl
  have hlim := hd0.mul_const (exp l)
  rw [zero_mul] at hlim
  filter_upwards [hk.eventually (eventually_ge_atTop (l+1)),
    hlim.eventually (gt_mem_nhds he)] with n hk' hε
  refine (maximal_likelihood (hm n) (hn n) (hc n) (h0 n) (hG n) hl₀ hk'
    (hd n) hε.le).trans_lt ((div_lt_iff₀ hl₀).mpr ?_)
  rw [mul_comm]
  exact (div_lt_iff₀ hδ).mp hl'

#check @maximal_mass_tendsto
#print axioms maximal_mass_tendsto
end DotBias6
