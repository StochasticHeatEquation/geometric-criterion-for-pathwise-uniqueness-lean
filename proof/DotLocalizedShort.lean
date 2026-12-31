import DotLocalizedMesh

/-! Depth and threshold selection. No uniform-in-time short estimate is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

theorem depth (t : Query) {R b : ℝ} (hr : 8 ≤ R) (hb : 0 < b) :
    ∃ J : ℕ, 2 * Real.exp (-(R^2*2^J)/256) / t.η ≤ b := by
  have hp := t.pos
  have hp' : 0 < R := by linarith
  obtain ⟨J,hj⟩ := exists_nat_gt (-(256*Real.log (b*t.η/2))/R^2)
  have h : -(R^2*2^J)/256 ≤ Real.log (b*t.η/2) := by
    have h' := (div_lt_iff₀ (by positivity : 0 < R^2)).mp
      (hj.trans_le (show (J:ℝ) ≤ 2^J by linarith [pow_two_bound J]))
    linarith only [h']
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at he
  exact ⟨J,(div_le_iff₀ hp).mpr (by linarith only [he])⟩

theorem short_scale (t : Query) (j N : ℕ) {a : ℝ} (ha : a ≤ N) :
    (remain t (j+1):ℝ)^(-a) ≤ ((8:ℝ)^N)^(j+1) := by
  have hp := NNReal.coe_pos.mpr (remain_pos t (j+1))
  have hu : (remain t (j+1):ℝ) ≤ 1 := by
    have ht : (t.v:ℝ) ≤ 2 := by exact_mod_cast t.hv'
    simp only [remain,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity),one_mul,pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n:=j)]
  have hv : 1 ≤ (t.v:ℝ) := by exact_mod_cast t.hv
  calc
    _ ≤ (remain t (j+1):ℝ)^(-(N:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hp hu (neg_le_neg ha)
    _ = ((8:ℝ)^(j+1)/(t.v:ℝ))^N := by
      rw [Real.rpow_neg hp.le,Real.rpow_natCast]
      simp only [remain,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,← inv_pow,inv_div]
    _ ≤ ((8:ℝ)^(j+1))^N := pow_le_pow_left₀ (by positivity)
      (div_le_self (by positivity) hv) _
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem Flow.short_mono (h : Flow ρ f) {s : ℝ≥0} {g : Test} {K K' δ : ℝ}
    (hs : Short ρ f s g K δ) (hk : K ≤ K') : Short ρ f s g K' δ := by
  intro x y ord
  exact (hs x y ord).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hk (amount_nn (p:=(x,y)) ord _)) le_rfl)
      (h.lap_bounds s g x).1)

variable {I : Type*} {l : Filter I} {P : I → Measure E} [∀ n, IsProbabilityMeasure (P n)]
  {F : I → Reader E}

/-- Fixed positive duration and fixed test. The error is uniform over
all ordered finite starts inside Short. -/
def LocalShort (l : Filter I) (P : I → Measure E) (F : I → Reader E) (K a : ℝ) : Prop :=
  ∀ (t : Query) (R : ℝ) (ε : ℝ≥0), 8 ≤ R → 0 < ε →
    ∀ s : ℝ≥0, 0 < s → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in l, Short (P n) (F n) s (t.full R ε) (K * (s:ℝ)^(-a)) δ

theorem eventual_controls {R K a A : ℝ} {ε : ℝ≥0} (hr : 8 ≤ R) (he : 0 < ε)
    (hk : 0 ≤ K) (ha : 0 < A) (N : ℕ) (hn : a ≤ N) (half : ratio (8^N) R ≤ 1/2)
    (flow : ∀ n, Flow (P n) (F n)) (ot : ∀ n, OrderTests (P n) (F n))
    (short : LocalShort l P F K a) (t : Query) :
    ∃ J : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
      Controls (P n) (F n) (mesh t R K (8^N) hk (by positivity) half)
        (t.small R) (t.shell R) (penalty ε) A δ J := by
  obtain ⟨J,hJ⟩ := depth t hr (by positivity : 0 < 1/(8*A))
  refine ⟨J,?_⟩
  intro δ hd
  have sh : ∀ᶠ n in l, ∀ j ∈ Finset.range J,
      Short (P n) (F n) (remain t (j+1)) (t.full R ε)
        (K * ((8:ℝ)^N)^(j+1)) δ := by
    apply (eventually_all_finset _).mpr
    intro j _
    filter_upwards [short t R ε hr he _ (remain_pos t (j+1)) δ hd] with n h
    exact (flow n).short_mono h (mul_le_mul_of_nonneg_left (short_scale t j N hn) hk)
  filter_upwards [sh] with n hs
  refine ⟨fun j hj => hs j (Finset.mem_range.mpr hj),?_,?_,?_⟩
  · intro j _ y
    exact (ot n).region (elapsed_pos t j) (region_borel R j) (region_borel R (j+1)).compl
      (width_nn hr (j+1)) (successive_sep R j)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (step_exp t R j)) (by norm_num)) y
  · intro j _ y
    exact (ot n).total (elapsed_pos t j) y.ord
  · intro y
    exact (ot n).shell t (remain_pos t J) (region_borel R J) (width_nn hr J)
      (final_sep hr J) ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (last_exp t R J))
          (by norm_num : (0:ℝ) ≤ 2)) t.pos.le).trans hJ) y

end DotIntegrals.Localized
end
