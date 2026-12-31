import DotBias6.SampleSequence

/-! The sample spaces, laws and filtrations are allowed to vary with n. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Stable Unified.Local16 Unified.Local16.Bias
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

/-- Each term is a pair on its own stochastic basis, but the driver and the
coefficient within a pair are the same. The time and field parameters are unrestricted. -/
def SameInput {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (α γ : ℝ) (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  (∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) ∧
  ((α = 2 ∧ ∃ (W : WhiteNoise P F) (c : SHEClosed.Conditional.Scheme 2),
      WhitePath W c γ μ X u ∧ WhitePath W c γ ν Y v) ∨
    ∃ (a : Index) (_ : α = a.val) (D : MarkedPRM a P F)
      (ξ : ℝ) (hξ : 0 < ξ) (A : Set ℝ) (hI : A.OrdConnected)
      (hB : a.val < 2 → Bornology.IsBounded A) (hFull : a.val = 2 → A = univ),
      MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u ∧
      MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {α γ d K G l : ℝ} {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem sampling_law (h : SameInput P F α γ μ ν X Y u v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := law P Z T
    1 < α ∧ Martingale Z F P ∧ (∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) ∧
      (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂P, Z 0 ω = 1) ∧
      (∀ᵐ l : ℝ ∂volume, 0 < l → Eligible Q Z T α l) := by
  intro Z Q
  rcases h with ⟨ho,⟨rfl,W,c,hx,hy⟩|⟨a,rfl,D,ξ,hξ,A,hI,hB,hFull,hx,hy⟩⟩
  · obtain ⟨hm,hn,h0,hc,_⟩ := white_ratio hx hy ho hd he
    exact ⟨by norm_num,hm,hn,hc,h0,ae_of_all _ (white_eligible hx hy ho hd he T)⟩
  · have hs := marked_mass_change hx hy ho hd he T
    have X' := Couple.L28Jump.of_marked hI.measurableSet hx
    have Y' := Couple.L28Jump.of_marked hI.measurableSet hy
    exact ⟨a.property.1,hs.density,ratio_nonneg ho hd,ratio_paths_l28 X' Y' d,
      ratio_initial_l28 X' Y' hd he,hs.overshoot⟩

theorem stopped_entropy_actual (h : SameInput P F α γ μ ν X Y u v)
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    (hl : 1 < l) (hlK : l < K-1)
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂law P (ratio X Y d) T) < G)
    (hlevel : Eligible (law P (ratio X Y d) T) (ratio X Y d) T α l) :
    let Z := ratio X Y d
    let Q := law P Z T
    ∀ ζ, IsStoppingTime F ζ → ζ ≤ closedPassage Z T l →
      Integrable (fun ω => log (stoppedValue Z ζ ω)) Q ∧
      (∫ ω, log (stoppedValue Z ζ ω) ∂Q) ≤ G + 1 / (α-1) ∧
      Integrable (fun ω => negLog (stoppedValue Z ζ ω)) Q ∧
      (∫ ω, negLog (stoppedValue Z ζ ω) ∂Q) ≤ 1 / exp 1 := by
  obtain ⟨ha,hm,hn,hc,h0,_⟩ := sampling_law h hd he T
  exact uniform_closed_passage hm hn hc h0 ha hl hlK hG hlevel

end

theorem low_entropy_actual {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    {F : ∀ n, Filtration ℝ≥0 (m n)} {P : ∀ n, Measure (Ω n)}
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    [hF : ∀ n, (F n).IsComplete (P n)] [hR : ∀ n, (F n).IsRightContinuous]
    {μ ν : ℕ → FiniteMeasure ℝ} {X Y : ∀ n, Paths.Process (Ω n)} {u v : ∀ n, Paths.Field (Ω n)}
    {k d : ℕ → ℝ} {γ G α : ℝ} {T : ℝ≥0}
    (h : ∀ n, SameInput (P n) (F n) α γ (μ n) (ν n) (X n) (Y n) (u n) (v n))
    (hd : ∀ n, 0 < d n) (he : ∀ n, ((μ n).mass : ℝ) - ((ν n).mass : ℝ) = d n)
    (hd0 : Tendsto d atTop (𝓝 0)) (hk : Tendsto k atTop atTop) (hg : 0 < G)
    (hG : ∀ n, (∫ ω, min (k n) (log (ratio (X n) (Y n) (d n) T ω))
      ∂law (P n) (ratio (X n) (Y n) (d n)) T) < G) :
    let Z := fun n => ratio (X n) (Y n) (d n)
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
  intro Z Q C e
  have h' (n) := sampling_law (h n) (hd n) (he n) T
  exact low_entropy_sequence (fun n => (h' n).2.1)
    (fun n => (h' n).2.2.1) (fun n => (h' n).2.2.2.1)
    (fun n => (h' n).2.2.2.2.1) hG hk hd hd0 (h' 0).1 hg
    (fun n => (h' n).2.2.2.2.2)

#check @stopped_entropy_actual
#check @low_entropy_actual
#print axioms sampling_law
#print axioms stopped_entropy_actual
#print axioms low_entropy_actual
end DotBias6
