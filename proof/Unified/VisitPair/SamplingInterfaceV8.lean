import Unified.VisitPair.BiasedFirstSamplingV8
import L36ManyFirst

/-! Compatibility with the original ordinary first window and the existing
sampling convention. The rate is equivalent to the first request alone.
No second request, new sequence or translated short estimate occurs in
the equivalence or in the finite-family transfer. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology

namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

universe w j
variable {α γ u H C₂ c C e : ℝ}

theorem first_at_iff_request (win : FirstWindow.{w} α γ H C₂ c C)
    (hu : 0 < u) (b : Strong.Fixed α) (he : 0 ≤ e) :
    FirstAt.{w} b γ u H C₂ c C e ↔
    RequestBound (FirstWindow.requestOne.{w,j} win (powerIndex α γ) u 2 1 hu
      (by norm_num) zero_lt_one) b.ξ b.A e := by
  constructor
  · intro first θ x eligible
    rcases eligible with ⟨hx,t,hξ,hA,hμ,hθ⟩
    have hb := first x hx (ToMany.ordinary t) hξ hA hμ t.supp t.size
    change |1 * θ.down| ≤ e
    rw [hθ,one_mul,abs_of_nonneg (le_max_left _ _)]
    exact max_le he (sub_le_comm.mp hb)
  · intro bound x hx q hξ hA hμ hs hz
    exact sub_le_comm.mp
      (request_bound bound hx (ToMany.trial q ⟨hs,hz⟩) hξ hA hμ)

theorem first_rate_iff_majorant (win : FirstWindow.{w} α γ H C₂ c C)
    (hu : 0 < u) (p : ℕ → ManyLog.Pair.{w} α γ) :
    FirstRate p u H C₂ c C ↔
      ∃ ε, Majorant (FirstWindow.requestOne.{w,j} win (powerIndex α γ) u 2 1 hu
          (by norm_num) zero_lt_one)
        (fun n => (p n).coef.ξ) (fun n => (p n).coef.A) (fun n => (p n).m) ε := by
  constructor
  · rintro ⟨ε,he,rate,ordinary⟩
    refine ⟨ε,he,rate,?_⟩
    filter_upwards [ordinary] with n hn
    exact (first_at_iff_request.{w,j} win hu (p n).coef (he n)).mp hn
  · rintro ⟨ε,he,rate,bound⟩
    refine ⟨ε,he,rate,?_⟩
    filter_upwards [bound] with n hn
    exact (first_at_iff_request.{w,j} win hu (p n).coef (he n)).mpr hn

/-- Literal A and E on the original Q, with actual gap measures in the
indicators and real times t-h and t-h+u, for any fixed finite family. -/
theorem sampling_windows (W : ManyLog.Windows) (p : ℕ → ManyLog.Pair.{w} α γ)
    (tail : ManyLog.MaxSmall p) (I : Finset ℕ)
    (first : ∀ i ∈ I, FirstRate p (W.u i) W.H W.C₂ W.first W.C₀) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ i ∈ I, W.first * W.ancestor (p n) i - r n ≤ W.firstMass (p n) i := by
  have hd : 1 ≤ W.D := by linarith [W.H_large,W.D_large]
  obtain ⟨r,hr,lim,bound⟩ := finite_grids I fun i hi =>
    at_grid p hd W.H_large W.first_pos tail i (first i hi)
  refine ⟨r,hr,lim,?_⟩
  intro n i hi
  rw [ToMany.ancestor_eq,ToMany.first_mass_eq]
  exact bound n i hi

/-- Downstream test against the existing finite-grid error table.
Only the selected first observation is read. -/
theorem sampling_selected (W : ManyLog.Windows) (p : ℕ → ManyLog.Pair.{w} α γ)
    (errors : ManyLog.Errors.{w} α γ W) (tail : ManyLog.MaxSmall p) (I : Finset ℕ)
    (small : ∀ i ∈ I, ManyLog.Small p [errors.observe i]) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ i ∈ I, W.first * W.ancestor (p n) i - r n ≤ W.firstMass (p n) i := by
  apply sampling_windows W p tail I
  intro i hi
  exact (first_rate_iff_majorant.{w,w+1} (ToMany.recover_first errors) (W.u_pos i) p).mpr
    (ToMany.selected_error (e:=errors) (i:=i) (small i hi))

end Unified.VisitPair.FirstSampling
