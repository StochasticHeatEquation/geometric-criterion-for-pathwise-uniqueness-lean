import Unified.RenewWhite

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Filtration ℝ≥0 m}

/-- Interleave the two noises. On rectangles the observations are a.s. constant
in the sequence index. Convergence in measure on every noise set then forces
the even and odd subsequences to agree there, even across filtrations. -/
theorem white_ext (W : WhiteNoise P F) (U : WhiteNoise P G)
    (hr : ∀ (D : SpatialCell) (s t : ℝ≥0), s ≤ t →
      W.value (D.rectangle s t) =ᵐ[P] U.value (D.rectangle s t))
    (A : NoiseSet) : W.value A =ᵐ[P] U.value A := by
  let Z (n : ℕ) : Σ L : Filtration ℝ≥0 m, WhiteNoise P L :=
    if n % 2 = 0 then ⟨F,W⟩ else ⟨G,U⟩
  let read (z : Σ L : Filtration ℝ≥0 m, WhiteNoise P L) (B : NoiseSet) := z.2.value B
  have hb (D : SpatialCell) (s t : ℝ≥0) (hst : s ≤ t) :
      ∃ Y : Ω → ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n => (Z n).2.value (D.rectangle s t) ω) atTop (𝓝 (Y ω)) := by
    refine ⟨W.value (D.rectangle s t),?_⟩
    filter_upwards [hr D s t hst] with ω hw
    apply tendsto_const_nhds.congr
    intro n
    change _ = read (Z n) _ _
    by_cases hn : n % 2 = 0
    · rw [show Z n = ⟨F,W⟩ from ite_eq_left hn]
    · rw [show Z n = ⟨G,U⟩ from ite_eq_right hn]; exact hw
  obtain ⟨Y,_,hy⟩ := value_limit (G := fun n => (Z n).1) (fun n => (Z n).2) hb A
  have hsub {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {f : Ω → ℝ}
      (he : ∀ n, (Z (k n)).2.value A = f) : f =ᵐ[P] Y := by
    obtain ⟨j,_,hj⟩ := (hy.comp hk).exists_seq_tendsto_ae
    filter_upwards [hj] with ω hw
    simpa only [Function.comp_apply,he] using
      (tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => congrFun (he (j n)).symm ω)) hw)
  have h₀ : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h₁ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := tendsto_atTop_mono (fun n => by omega) h₀
  exact (hsub h₀ (f:=W.value A) (fun n => congrArg (fun z => read z A)
    (show Z (2*n) = ⟨F,W⟩ from ite_eq_left (by omega)))).trans
    (hsub h₁ (f:=U.value A) (fun n => congrArg (fun z => read z A)
      (show Z (2*n+1) = ⟨G,U⟩ from ite_eq_right (by omega)))).symm

variable [F.IsComplete P] [F.IsRightContinuous]
    (W : WhiteNoise P F) {τ σ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hσ : IsStoppingTime (filtration hτ) (fun ω => (σ ω : WithTop ℝ≥0)))

theorem randomWhite_iterate (A : NoiseSet) :
    (randomWhite (randomWhite W hτ) hσ).value A =ᵐ[P]
      (randomWhite W (add_stopping hτ hσ)).value A := by
  apply white_ext
  intro D s t hst
  filter_upwards [random_rect (randomWhite W hτ) hσ D s t hst,
    random_rect W (add_stopping hτ hσ) D s t hst,
    walsh_shift W hτ (hD F D) (lD P D)] with ω hw hu hv
  change ∀ t, localIntegral (randomWhite W hτ) (hD (filtration hτ) D) (lD P D) t ω =
    localIntegral W (hD F D) (lD P D) (τ ω+t) ω -
      localIntegral W (hD F D) (lD P D) (τ ω) ω at hv
  rw [hw,hu,hv,hv,add_assoc,add_assoc,sub_sub_sub_cancel_right]

end Unified.Shift
#print axioms Unified.Shift.white_ext
#print axioms Unified.Shift.randomWhite_iterate
