import DotBias6.ClosedPassage

/-! The sample spaces, laws and filtrations are allowed to vary with n. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

theorem low_entropy_sequence {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} {P : ∀ n, Measure (Ω n)}
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hF : ∀ n, (F n).IsComplete (P n)] [hR : ∀ n, (F n).IsRightContinuous]
    {Z : ∀ n, ℝ≥0 → Ω n → ℝ} {k d : ℕ → ℝ} {G α : ℝ} {T : ℝ≥0}
    (hm : ∀ n, Martingale (Z n) (F n) (P n))
    (hn : ∀ n, ∀ᵐ ω ∂P n, ∀ t, 0 ≤ Z n t ω)
    (hc : ∀ n, ∀ᵐ ω ∂P n, IsCadlag (fun t => Z n t ω))
    (h0 : ∀ n, ∀ᵐ ω ∂P n, Z n 0 ω = 1)
    (hG : ∀ n, (∫ ω, min (k n) (log (Z n T ω)) ∂law (P n) (Z n) T) < G)
    (hk : Tendsto k atTop atTop) (hd : ∀ n, 0 < d n)
    (hd0 : Tendsto d atTop (𝓝 0)) (ha : 1 < α) (hg : 0 < G)
    (hel : ∀ n, ∀ᵐ l : ℝ ∂volume, 0 < l → Eligible (law (P n) (Z n) T) (Z n) T α l) :
    let Q := fun n => law (P n) (Z n) T
    let C := lowConstant α
    let e := fun n => remainder G (k n)
    0 < C ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Q n).real
      {ω | ∃ t ≤ T, ε < d n * Z n t ω}) atTop (𝓝 0)) ∧
    ∃ θ : ∀ n, Ω n → WithTop ℝ≥0, ∀ n,
      IsStoppingTime (F n) (θ n) ∧ (∀ ω, θ n ω ≤ (T : WithTop ℝ≥0)) ∧
      IsProbabilityMeasure (stopLaw (P n) (Z n) (θ n)) ∧
      (∀ A, MeasurableSet A → |(stopLaw (P n) (Z n) (θ n)).real A - (Q n).real A| ≤ e n) ∧
      Monotone (H (Q n) (Z n) (θ n)) ∧ H (Q n) (Z n) (θ n) T ≤ C * (1+G) ∧
      (∀ s, Integrable (fun ω => stoppedProcess (Z n) (θ n) s ω *
         log (stoppedProcess (Z n) (θ n) s ω)) (P n) ∧
        H (Q n) (Z n) (θ n) s = ∫ ω, stoppedProcess (Z n) (θ n) s ω *
          log (stoppedProcess (Z n) (θ n) s ω) ∂P n) ∧
      ∀ v c : ℝ, 0 ≤ v → (∀ t ∈ Icc (5/4:ℝ) (3/2), t+c+v ≤ (T:ℝ)) →
        IntegrableOn (realOsc (Q n) (Z n) c v) (Ioc (5/4:ℝ) (3/2)) volume ∧
        (∫ t in Ioc (5/4:ℝ) (3/2), realOsc (Q n) (Z n) c v t) ≤ C * (1+G) * v + e n / 4 := by
  intro Q C e
  have hp : 0 < price (log 2 / 2) := price_pos (half_pos (Real.log_pos (by norm_num)))
  have hc' : 0 < C := by
    have h : 0 < α-1 := sub_pos.mpr ha
    unfold C lowConstant
    positivity
  refine ⟨hc',remainder_tendsto hk G,fun _ he =>
    maximal_mass_tendsto hm hn hc h0 hG hk hd hd0 he,?_⟩
  choose θ hθ using fun n => low_entropy (hm n) (hn n) (hc n) (h0 n) ha hg (hG n) (hel n)
  refine ⟨θ,fun n => ?_⟩
  obtain ⟨hs,ht,hp',htv,hmono,hb,hi,hosc⟩ := hθ n
  refine ⟨hs,ht,hp',htv,hmono,hb,hi,?_⟩
  intro v c hv ht'
  have hh := ordinary_osc (hm n) (hn n) (hc n) (h0 n) hv ht'
  have he : 0 ≤ e n := by
    unfold e remainder
    split_ifs with h
    · have : 0 < k n := by linarith
      positivity
    · exact zero_le_one
  exact ⟨hh.1,(ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * (1+G) * v + e n / 4)).mp
    (hh.2.le.trans (hosc v c hv ht'))⟩

#check @low_entropy_sequence
#print axioms low_entropy_sequence
end DotBias6
