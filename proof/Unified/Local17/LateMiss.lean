import Unified.Local17.LateChain

open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical

variable {Ω : Type*} [m : MeasurableSpace Ω] {p : Measure Ω} {F : Filtration ℕ m}
    {X : ℕ → Ω → FM} {x : FM} {Q : Kernel FM FM} {K : Law} {k b M q r C D : ℝ}

theorem chain_step (chain : CenterChain p F X Q x) (i : ℕ) {A : Set Ω}
    (ha : MeasurableSet[F i] A)
    {f : FM → ℝ} (mf : Measurable f) (nn : ∀ μ, 0 ≤ f μ)
    (iv : ∀ μ, Integrable f (Q μ)) :
    (∫⁻ ω in A, ENNReal.ofReal (f (X (i+1) ω)) ∂p) =
      ∫⁻ ω in A, ENNReal.ofReal (act Q f (X i ω)) ∂p := by
  refine (chain.2.2 i A ha _ mf.ennreal_ofReal).trans ?_
  apply lintegral_congr
  intro ω
  exact (ofReal_integral_eq_lintegral_ofReal (iv _) (ae_of_all _ nn)).symm

theorem chain_start [IsProbabilityMeasure p] (chain : CenterChain p F X Q x)
    (iv : ∀ n : ℕ, ∀ μ, Integrable ((act Q)^[n] lateV) (Q μ)) (s n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((act Q)^[n] lateV (X s ω)) ∂p) =
      ENNReal.ofReal ((act Q)^[s+n] lateV x) := by
  induction s generalizing n with
  | zero =>
    rw [zero_add]
    refine (lintegral_congr_ae (g:=fun _ => ENNReal.ofReal ((act Q)^[n] lateV x)) ?_).trans ?_
    · filter_upwards [chain.2.1] with ω hw
      rw [hw]
    · simp
  | succ s ih =>
    have h := chain_step chain s (A:=univ) MeasurableSet.univ
      (measurable_iterate (P:=Q) lateV_meas n) (iterate_nonneg lateV_nonneg n) (iv n)
    rw [Measure.restrict_univ] at h
    rw [h, Nat.succ_add, ← Nat.add_succ, ← ih (n+1), Function.iterate_succ_apply']

/-- An off-box transition is integrated only on the past event excluding the
current state. This is multiplication by the indicator after applying P. -/
theorem miss_step (chain : CenterChain p F X Q x)
    (iv : ∀ μ, Integrable lateV (Q μ)) (hq : 0 ≤ q)
    (off : ∀ μ ∉ lateBox M, act Q lateV μ ≤ q * lateV μ) (s l : ℕ) :
    (∫⁻ ω in lateMiss X M s l, ENNReal.ofReal (lateV (X (s+l) ω)) ∂p) ≤
      ENNReal.ofReal q ^ l * (∫⁻ ω, ENNReal.ofReal (lateV (X s ω)) ∂p) := by
  induction l with
  | zero => simp [lateMiss]
  | succ l ih =>
    let A := lateMiss X M s (l+1)
    have ha : MeasurableSet[F (s+l)] A := by
      rw [show A = _ from lateMiss_succ X M s l]
      exact (lateMiss_meas chain.1 M s l).inter (chain.1 _ (lateBox_meas M).compl)
    rw [← Nat.add_assoc,chain_step chain (s+l) ha lateV_meas lateV_nonneg iv,
      pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ih _)
    have hsub : A ⊆ lateMiss X M s l := by
      rw [show A = _ from lateMiss_succ X M s l]
      exact inter_subset_left
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set hsub) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (F.le _ _ ha) ?_
    intro ω hω
    rw [← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal (off _ (hω (s+l) ⟨by omega,by omega⟩))

theorem late_miss_bound [IsProbabilityMeasure p]
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hd : 0 ≤ D)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (chain : CenterChain p F X (full K k b) x) {n l : ℕ} (hl : l ≤ n)
    {H : Set Ω} (hit : CellBound p F X n H D) :
    p (lateMiss X M (n-l) l ∩ H) ≤
      ENNReal.ofReal (D * C * (b ^ (3/2:ℝ)) ^ l * r ^ (n-l) * lateV x) := by
  have hq := (Real.rpow_pos_of_pos hb.1 (3/2:ℝ)).le
  have iv := late_integrable hb law hm hq off
  have h := miss_step chain (iv 0) hq (late_off hb.1 (law 0) off) (n-l) l
  rw [Nat.sub_add_cancel hl] at h
  have hs := chain_start chain iv (n-l) 0
  rw [Nat.add_zero,Function.iterate_zero_apply] at hs
  rw [hs] at h
  have ha := lateMiss_meas chain.1 M (n-l) l
  rw [Nat.sub_add_cancel hl] at ha
  refine (hit _ ha).trans ((mul_le_mul_right h _).trans ?_)
  refine (mul_le_mul_right (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (late_growth hb.1 (law 0) hg (n-l) x)) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (pow_nonneg hq _),
    ← ENNReal.ofReal_mul hd]
  congr 1
  ring

end Unified.Local17.Physical

#check Unified.Local17.Physical.chain_step
#print axioms Unified.Local17.Physical.chain_step
#check Unified.Local17.Physical.chain_start
#print axioms Unified.Local17.Physical.chain_start
#check Unified.Local17.Physical.miss_step
#print axioms Unified.Local17.Physical.miss_step
#check Unified.Local17.Physical.late_miss_bound
#print axioms Unified.Local17.Physical.late_miss_bound
