import Unified.VisitPair.FirstGrid46
import DotBias6.Sequence

/-! The maximal mass tail for the actual sampling pair follows from
the original low truncated log gain. Probability spaces may vary. -/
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

/-- Use the very same terminal bias and mass as the sampling law. -/
theorem mass_tail (p : ℕ → ManyLog.Pair.{w} α γ)
    (ok : RootAux.Admissible α γ) {K : ℕ → ℝ} {G : ℝ}
    (hk : Tendsto K atTop atTop)
    (hm : Tendsto (fun n => (p n).m) atTop (𝓝 0))
    (low : ∀ n, (p n).gain (K n) < G) : ManyLog.MaxSmall p := by
  intro ε he
  let mm : ∀ n, MeasurableSpace (p n).Ω := fun n => (p n).space
  let ip : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
  let ic : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
  let ir : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
  have h := DotBias6.maximal_mass_tendsto
    (Ω:=fun n => (p n).Ω) (F:=fun n => (p n).F) (P:=fun n => (p n).P)
    (Z:=fun n => (p n).D) (T:=2) (k:=K) (G:=G) (d:=fun n => (p n).m)
    (fun n => (p n).martingale) (fun n => (p n).nonneg ok)
    (fun n => (p n).cadlag) (fun n => (p n).initial) low hk
    (fun n => (p n).m_pos) hm he
  simp only [ManyLog.Pair.mass_eq] at h
  exact h

theorem sampling_tail {d : ManyLog.Data α γ} {p : ℕ → ManyLog.Pair.{w} α γ}
    {K : ℕ → ℝ} (s : ManyLog.Sampling d p K) : ManyLog.MaxSmall p :=
  mass_tail p d.admissible s.diverges s.mass s.low

/-- Apply the existing V8 transfer after discharging both of its inputs
on the selected sequence. -/
theorem sampled_observations (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (hD : 1 ≤ D) (p : ℕ → ManyLog.Pair.{w} α γ)
    (ok : RootAux.Admissible α γ) {K : ℕ → ℝ} {G : ℝ}
    (hk : Tendsto K atTop atTop)
    (hm : Tendsto (fun n => (p n).m) atTop (𝓝 0))
    (low : ∀ n, (p n).gain (K n) < G)
    (bound : ∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (unitTime D i)
      H C₂ c C (rate n*(p n).m)) :
    ∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ i ∈ I, c * ancestor (p n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
        observed (p n) (ManyLog.h i) (unitTime D i) H (c/2) C := by
  have tail := mass_tail p ok hk hm low
  have ord := rate_of_prefix p bound
  obtain ⟨a,b,B,_,_,_,rfl,rfl,rfl,use⟩ :=
    biased_first_sampling_visit_v8.{w} hH hc hC α γ C₂
  exact fun I => use D hD p ((maximal_iff p).mp tail) I (fun i _ => ord i)

end Unified.VisitPair.FirstSampling
