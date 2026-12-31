import Unified.Local20.SingleMass

/-! Localization of the two inputs on the original filtration. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}

def stop (q : Ω → Field) (n : ℕ) := Tail.hit (mass q) 1 n

theorem is_stop (hq : Cap.Density P F q) (n : ℕ) :
    IsStoppingTime F (fun ω => (stop q n ω : WithTop ℝ≥0)) :=
  Tail.hit_stop (mass_adapted hq) (Tail.detect_mono (mass_mono q)) 1 n

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem stop_bound (hq : Cap.Density P F q) (n : ℕ) (ω : Ω) :
    mass q (stop q n ω) ω ≤ n := by
  have hc : Tail.ClockCap (mass q) := by
    rw [mass_eq hq]
    exact Tail.clock_cap_of_integral _
  exact hc 1 n ω

theorem clip_mem (hq : Cap.Density P F q) (n : ℕ) :
    MemLp (fun ω => ∫ y, clip q (stop q n) ω y ∂slab) 2 P := by
  have h := clip_data hq (is_stop hq n)
  apply MemLp.of_bound h.meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (n:ℝ)
  filter_upwards [h.mass,h.nonneg] with ω hi hp
  change ‖∫ y, clip q (stop q n) ω y ∂slab‖ ≤ (n:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg_of_ae hp)]
  have he := ofReal_integral_eq_lintegral_ofReal hi hp
  have he' : ENNReal.ofReal (∫ y, clip q (stop q n) ω y ∂slab) ≤ n :=
    he.trans_le (stop_bound hq n ω)
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp (by simpa using he')

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem stop_full (hq : Cap.Density P F q) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, stop q n ω = 1 := by
  filter_upwards [hq.mass] with ω hi
  have h : Integrable (clip q (fun _ => 1) ω) slab :=
    hi.indicator (measurableSet_le measurable_fst.real_toNNReal measurable_const)
  have hf : mass q 1 ω ≠ ∞ := by
    refine ne_top_of_le_ne_top h.hasFiniteIntegral.ne ?_
    apply lintegral_mono
    intro y
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop n] with k hk
  refine le_antisymm (Tail.hit_le _ _ _ _) (not_lt.mp ?_)
  intro h
  obtain ⟨t,ht,hk'⟩ := (Tail.hit_lt (le_refl (1:ℝ≥0))).mp h
  exact hn.not_ge (((Nat.cast_le.mpr hk).trans hk'.le).trans (mass_mono q ω ht.le))

def start (ξ : Ω → FiniteMeasure ℝ) (n : ℕ) (ω : Ω) :=
  if ((ξ ω).mass : ℝ) ≤ (n : ℝ) then ξ ω else 0

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem start_meas (hξ : Measurable[F 0] ξ) (n : ℕ) : Measurable[F 0] (start ξ n) :=
  Measurable.ite (measurableSet_le (Clock.measurable_mass.comp hξ) measurable_const)
    hξ measurable_const

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem start_mem (P : Measure Ω) [IsProbabilityMeasure P] (hξ : Measurable[F 0] ξ) (n : ℕ) :
    MemLp (fun ω => ((start ξ n ω).mass : ℝ)) 2 P := by
  apply MemLp.of_bound (Clock.measurable_mass.comp
    ((start_meas hξ n).mono (F.le 0) le_rfl)).aestronglyMeasurable (n:ℝ)
  filter_upwards with ω
  change ‖((start ξ n ω).mass : ℝ)‖ ≤ (n:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
  unfold start
  split
  · assumption
  · simp

end Unified.Local20.Single
