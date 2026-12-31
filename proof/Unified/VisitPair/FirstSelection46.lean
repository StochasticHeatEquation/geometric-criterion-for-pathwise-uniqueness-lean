import Unified.VisitPair.MassRead46

/-! Exact simultaneous selection for the original positive lower cutoffs
and rich families of regularizations. The first error is rate n times the
original sampling mass, even when the local restart increment is zero. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
open G23.Sampling
open ManyLog (unitTime unitTime_pos)
universe w j
set_option maxHeartbeats 1200000
variable {α γ H C₂ c C D : ℝ}

/-- One choice from each family, shared by all fixed grids and the
pre-existing error lists. Neither of the two L51 inputs is assumed. -/
theorem select_first (win : FirstWindow.{w} α γ H C₂ c C)
    (hD : 0 < D) (extra : ℕ → List Profile.{w+1})
    {Ω : ℕ → Type j} (q : ∀ n, Ω n → ManyLog.Pair.{w} α γ)
    {d : ℕ → ℝ} (positive : ∀ n, 0 < d n)
    (lower : ∀ n i, d n ≤ (q n i).m)
    (rich : ∀ n δ R, 0 < δ → 0 < R →
      ∃ i, Within δ R (q n i).coef.ξ (q n i).coef.A) :
    ∃ a : ∀ n, Ω n,
      let p := fun n => q n (a n)
      (∀ n, Within (rate n) ((n:ℝ)+1) (p n).coef.ξ (p n).coef.A) ∧
      (∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (unitTime D i)
        H C₂ c C (rate n*(p n).m)) ∧
      (∀ i, FirstRate p (unitTime D i) H C₂ c C) ∧
      ∀ i, ManyLog.Small p (extra i) := by
  have step (n : ℕ) : ∃ a : Ω n,
      Within (rate n) ((n:ℝ)+1) (q n a).coef.ξ (q n a).coef.A ∧
      (∀ i ≤ n, FirstAt.{w} (q n a).coef γ (unitTime D i)
        H C₂ c C (rate n*(q n a).m)) ∧
      (∀ i ≤ n, Uniform (extra i) (q n a).coef.ξ (q n a).coef.A (q n a).m (rate n)) := by
    obtain ⟨δ,R,hδ,hR,lo,hi,bound⟩ := finite_first_thresholds win hD extra n (positive n)
    obtain ⟨a,h⟩ := rich n δ R hδ hR
    exact ⟨a,h.weaken lo hi,bound (q n a) h (lower n a)⟩
  choose a key first other using step
  let p := fun n => q n (a n)
  exact ⟨a,key,first,rate_of_prefix p first,other_small p extra other⟩

/-- The physical rate in the sampling convention, without any assumed
window or error profile. The maximal mass estimate and the biased
inequality follow under the original low-gain conditions. -/
theorem physical_first_sampling_rate
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
    ∀ D : ℝ, 1 ≤ D → ∀ extra : ℕ → List Profile.{w+1},
    ∀ (Ω : ℕ → Type j) (q : ∀ n, Ω n → ManyLog.Pair.{w} α γ) (d : ℕ → ℝ),
    (∀ n, 0 < d n) → (∀ n i, d n ≤ (q n i).m) →
    (∀ n δ R, 0 < δ → 0 < R → ∃ i, Within δ R (q n i).coef.ξ (q n i).coef.A) →
    ∃ a : ∀ n, Ω n,
      let p := fun n => q n (a n)
      (∀ n, Within (rate n) ((n:ℝ)+1) (p n).coef.ξ (p n).coef.A) ∧
      (∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (unitTime D i)
        H C₂ c C (rate n*(p n).m)) ∧
      (∀ i, FirstRate p (unitTime D i) H C₂ c C) ∧
      (∀ i, ManyLog.Small p (extra i)) ∧
      ∀ (K : ℕ → ℝ) (G : ℝ), Tendsto K atTop atTop →
      Tendsto (fun n => (p n).m) atTop (𝓝 0) → (∀ n, (p n).gain (K n) < G) →
      ManyLog.MaxSmall p ∧
      ∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ i ∈ I, c * ancestor (p n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
          observed (p n) (ManyLog.h i) (unitTime D i) H (c/2) C := by
  obtain ⟨c,C,hc,hC,win⟩ := first_window_actual.{w} ha hg hH C₂
  refine ⟨c,C,hc,hC,win,?_⟩
  intro D hD extra Ω q d positive lower rich
  obtain ⟨a,key,first,ord,other⟩ := select_first win (zero_lt_one.trans_le hD)
    extra q positive lower rich
  refine ⟨a,key,first,ord,other,?_⟩
  intro K G hk hm low
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  let p := fun n => q n (a n)
  exact ⟨mass_tail p ok hk hm low,sampled_observations hH hc hC hD p ok hk hm low first⟩

end Unified.VisitPair.FirstSampling
