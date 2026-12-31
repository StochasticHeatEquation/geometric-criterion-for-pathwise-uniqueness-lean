import L14Increment.C35Support
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

variable {i : Option Stable.Index} {γ : ℝ} {ν δ : FiniteMeasure ℝ}
  {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}
  {φ : ℕ → ℕ} {ξ : ℕ → Base i} {z : Full} {T : ℝ≥0}
  {R : Rows i hg ν δ}

abbrev above := upperField (Prod.fst : Full → Records)
abbrev below := lowerField (Prod.fst : Full → Records)

def result (i : Option Stable.Index) (γ : ℝ) (f : Resolve.Probe) (r : ℝ)
    (z : Full) (t : ℝ) : ℝ :=
  Real.exp (-(heat (line z.1.1.1) f r t.toNNReal - heat (line z.1.2.1) f r t.toNNReal) -
    Resolve.charge (excessField (orderedAlpha i * γ) below (Group12.Increment.gap above below))
      (orderedAlpha i) (orderedAlpha i * γ) f r t.toNNReal z)

theorem pass_limit (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (htall : ∀ n, T ≤ ((φ n+2:ℕ):ℝ≥0))
    (hx : Pass (fun n => tops R (φ n) (ξ n)) (line z.1.1.1) T)
    (hu : Pass (fun n => lows R (φ n) (ξ n)) (line z.1.2.1) T)
    (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ t ∂times T, Tendsto (fun n => R.test (φ n) f r t.toNNReal (ξ n)) atTop
      (𝓝 (result i γ f r z t)) := by
  filter_upwards [hx.heat_limit f r,hu.heat_limit f r,ae_restrict_mem measurableSet_Ioc]
    with t hx' hu' h
  have ht : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr h.2
  have hp := Real.toNNReal_pos.mpr h.1
  have hc := charge_limit i hg hφ (fun n => R.top (φ n)) (fun n => R.low (φ n))
    ξ above below z f r t.toNNReal (hx.strong.energy hx.point ht)
    (hu.strong.energy hu.point ht) (fun n => (good n).order (ht.trans (htall n)))
  simp only [Rows.test,trial,head,ite_eq_right hp.ne']
  exact Real.continuous_exp.continuousAt.tendsto.comp ((hx'.sub hu').neg.sub hc)

theorem extract (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (T : ℝ≥0) (d : ℕ → ℕ) (hd : StrictMono d) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n, T ≤ ((φ (d (s n))+2:ℕ):ℝ≥0)) ∧
      Pass (fun n => tops R (φ (d (s n))) (ξ (d (s n)))) (line z.1.1.1) T ∧
      Pass (fun n => lows R (φ (d (s n))) (ξ (d (s n)))) (line z.1.2.1) T := by
  obtain ⟨N,hN⟩ := exists_nat_ge T
  let b (n : ℕ) := n+N
  have hb : StrictMono b := fun _ _ h => Nat.add_lt_add_right h N
  have ht (n) : T ≤ ((φ (d (b n))+2:ℕ):ℝ≥0) := by
    have hn : N ≤ φ (d (b n))+2 := by
      exact (Nat.le_add_left N n).trans ((hd.id_le (b n)).trans
        ((hφ.id_le (d (b n))).trans (Nat.le_add_right _ _)))
    exact hN.trans (by exact_mod_cast hn)
  obtain ⟨x,u⟩ := strong_pair good lim
  obtain ⟨j,hj,hx⟩ := (x.comp (hd.comp hb)).choose_pass T
  obtain ⟨k,hk,hu⟩ := ((u.comp (hd.comp hb)).comp hj).choose_pass T
  exact ⟨b ∘ j ∘ k,hb.comp (hj.comp hk),fun n => ht (j (k n)),hx.comp hk,hu⟩

theorem ae_subseq (hφ : StrictMono φ) (good : ∀ n, Good R (φ n) (ξ n))
    (lim : Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 z))
    (T : ℝ≥0) (d : ℕ → ℕ) (hd : StrictMono d) (f : Resolve.Probe) (r : ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, T ≤ ((φ (d (s n))+2:ℕ):ℝ≥0)) ∧
    ∀ᵐ t ∂times T, Tendsto (fun n => R.test (φ (d (s n))) f r t.toNNReal (ξ (d (s n))))
      atTop (𝓝 (result i γ f r z t)) := by
  obtain ⟨s,hs,ht,hx,hu⟩ := extract hφ good lim T d hd
  exact ⟨s,hs,ht,pass_limit (z:=z) (ξ:=ξ ∘ d ∘ s) (hφ.comp (hd.comp hs))
    (fun n => good (d (s n))) ht hx hu f r⟩

end TimeRead
end SHEUnified.L14Increment
