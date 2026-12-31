import Unified.VisitPair.FirstSelection46
import Unified.ManyLog.Gain

/-! Direct application to the physical counterfamilies of log-gain-proof.
The remaining lists (including any forms of the second observation or
the upper estimates) may be prescribed without a ManyLog.Errors table.
No log-gain or spectral conclusion is asserted here. -/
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

open ManyLog (Data Sampling LogGain Bad cap level cap_lim cap_mono counterfamilies)

/-- The complete original maximal mass tail in the existing main interface. -/
theorem physical_low_entropy (d : Data α γ) : ManyLog.LowEntropy.{w} d :=
  fun _ _ s => sampling_tail s

/-- A prescribed physical first window can be used in the same sequence
as every other fixed list in the eventual contradiction argument. -/
theorem sequence_for_window (d : Data α γ) (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (win : FirstWindow.{w} α γ H C₂ c C) (hD : 1 ≤ D)
    (extra : ℕ → List Profile.{w+1}) (fail : ¬ LogGain.{w} α γ d.C d.G) :
    ∃ p : ℕ → ManyLog.Pair.{w} α γ, Sampling d p cap ∧ ManyLog.MaxSmall p ∧
      (∀ i, ManyLog.Small p (extra i)) ∧
      (∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (unitTime D i)
        H C₂ c C (rate n*(p n).m)) ∧
      (∀ i, FirstRate p (unitTime D i) H C₂ c C) ∧
      ∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ i ∈ I, c * ancestor (p n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
          observed (p n) (ManyLog.h i) (unitTime D i) H (c/2) C := by
  choose m₀ pos _ rich using counterfamilies d fail
  let family := fun n => {p : ManyLog.Pair.{w} α γ // Bad d n (m₀ n) p}
  let q := fun n (a : family n) => a.val
  have hr : ∀ n δ R, 0 < δ → 0 < R →
      ∃ i, Within δ R (q n i).coef.ξ (q n i).coef.A := by
    intro n δ R hδ hR
    obtain ⟨p,hp,hb⟩ := rich n δ R hδ hR
    exact ⟨⟨p,hb⟩,hp⟩
  obtain ⟨a,key,first,ord,other⟩ := select_first win (zero_lt_one.trans_le hD) extra q
    pos (fun _ i => i.property.2.1) hr
  let p := fun n => q n (a n)
  have bad (n) : Bad d n (m₀ n) (p n) := (a n).property
  have lim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l₀ : Tendsto level atTop (𝓝 0) := by
    unfold level
    simpa only [zero_div] using lim.div_const (2:ℝ)
  have sample : Sampling d p cap := by
    refine ⟨cap_mono,cap_lim,?_,fun n => (bad n).1,fun n => (bad n).2.2.2,?_,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l₀
        (fun n => (p n).m_pos.le) (fun n => (bad n).2.2.1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun n => (p n).coef.pos.le) (fun n => (key n).2.1)
    · intro R
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop R)] with n hn
      have hR : R ≤ (n:ℝ)+1 := by linarith
      exact (Icc_subset_Icc (neg_le_neg hR) hR).trans (key n).2.2
  exact ⟨p,sample,sampling_tail sample,other,first,ord,
    sampled_observations hH hc hC hD p d.admissible cap_lim sample.mass sample.low first⟩

/-- The leading constants and the physical rate are proved here. In the
negated log-gain argument no first-window, error-rate or tail assumption
remains, and the other requests can be supplied as arbitrary lists. -/
theorem first_sampling_from_failure (d : Data α γ) (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
    ∀ D : ℝ, 1 ≤ D → ∀ extra : ℕ → List Profile.{w+1},
    ¬ LogGain.{w} α γ d.C d.G →
    ∃ p : ℕ → ManyLog.Pair.{w} α γ, Sampling d p cap ∧ ManyLog.MaxSmall p ∧
      (∀ i, ManyLog.Small p (extra i)) ∧
      (∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (unitTime D i)
        H C₂ c C (rate n*(p n).m)) ∧
      (∀ i, FirstRate p (unitTime D i) H C₂ c C) ∧
      ∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, ∀ i ∈ I, c * ancestor (p n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
          observed (p n) (ManyLog.h i) (unitTime D i) H (c/2) C := by
  have ok := d.admissible
  obtain ⟨c,C,hc,hC,win⟩ := first_window_actual.{w} (α:=α) (γ:=γ)
    ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ hH C₂
  exact ⟨c,C,hc,hC,win,fun _ hD => sequence_for_window d hH hc hC win hD⟩

end Unified.VisitPair.FirstSampling
