import G10Drift.Heat

/-! Transfer the full positive-lag estimate (Local18.actual_pointwise_bands, x=0).
No limiting assertion at zero lag is used. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12.Drift
namespace SHEUnified.Group10Drift
variable {K : Law} {k b s D l m C : ℝ}

variable {γ B : ℝ}

/-- Definitionally Physical.down. This import level does not require a driver. -/
def lowerEvent (K : Law) (b : ℝ) (μ : FM) :=
  (K (1-b).toNNReal μ).real {ν | moment ν b ≤ moment μ 1/2}

/-- Exactly the x = 0 instance of Local18.allPositiveLags. -/
def CenteredBands (K : Law) (k γ B : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → ∀ h : ℝ, 1 < h →
    let z := h ^ (-k) * HeatStart.evolve μ h 0
    0 < z ∧ ∀ n : ℕ,
      (K 1 μ).real {η | h ^ (-k) * HeatStart.evolve η (h - 1) 0 ≤ z / 2} ≤
        (B * (1 + z ^ γ) / (z / (4 * ((n : ℝ) + 1)))) ^ n

theorem unscale {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (μ : FM) (k : ℝ) :
    (s⁻¹)^(-k) * HeatStart.evolve (focus s k 0 μ) d 0 = moment μ (s*d) := by
  rw [centered,focus_probe hs hd,← mul_assoc,← Real.mul_rpow (by positivity) hs.le,
    inv_mul_cancel₀ hs.ne',Real.one_rpow,one_mul]

theorem physical_bands (sc : scaling K k) (input : CenteredBands K k γ B)
    (hb : b ∈ Ioo (0:ℝ) 1) (μ : FM) (ne : μ ≠ 0) (n : ℕ) :
    lowerEvent K b μ ≤
      (B * (1 + moment μ 1 ^ γ) / (moment μ 1 / (4 * ((n : ℝ) + 1)))) ^ n := by
  let s := 1-b
  have hs : 0 < s := sub_pos.mpr hb.2
  have h : 1 < s⁻¹ := one_lt_inv₀ hs |>.mpr (sub_lt_self _ hb.1)
  have u : s * (s⁻¹ - 1) = b := by rw [mul_sub,mul_inv_cancel₀ hs.ne',mul_one]; unfold s; ring
  have i := unscale hs (inv_pos.mpr hs) μ k
  rw [mul_inv_cancel₀ hs.ne'] at i
  have ns : focus s k 0 μ ≠ 0 := by
    intro e
    rw [e,centered,moment_zero,mul_zero] at i
    exact (moment_pos ⟨μ,ne⟩ zero_lt_one).ne i
  have q := (input _ ns _ h).2 n
  rw [i] at q
  have eq := sc s s 0 hs hs.le le_rfl μ
  rw [div_self hs.ne',Real.toNNReal_one] at eq
  let A := {η : FM | (s⁻¹)^(-k) * HeatStart.evolve η (s⁻¹ - 1) 0 ≤ moment μ 1/2}
  have ma : MeasurableSet A := by
    simp only [A,centered]
    exact measurableSet_le (measurable_const.mul (moment_meas (sub_pos.mpr h))) measurable_const
  have pull : focus s k 0 ⁻¹' A = {ν : FM | moment ν b ≤ moment μ 1/2} := by
    ext ν
    simp only [A,mem_preimage,mem_setOf_eq,unscale hs (sub_pos.mpr h),u]
  rw [← eq,map_measureReal_apply (focus_meas _ _ _) ma,pull] at q
  exact q

def Physical64 (K : Law) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : State, 1 ≤ Z μ →
    (1+Z μ)^64 * lowerEvent K b μ.val ≤ A

theorem of_bands (sc : scaling K k) (input : CenteredBands K k γ B)
    (hc : 0 ≤ B) (hg : 0 ≤ γ ∧ γ < 1) : Physical64 K := by
  obtain ⟨n,h⟩ := exists_nat_ge (64/(1-γ))
  have hn := (div_le_iff₀ (by linarith [hg.2] : 0 < 1-γ)).mp h
  refine ⟨2^64 * (8*((n:ℝ)+1)*B)^n,by positivity,?_⟩
  intro b hb μ hz
  exact (mul_le_mul_of_nonneg_left (physical_bands sc input hb μ.val μ.property n)
    (pow_nonneg (by linarith) _)).trans (bands64 hz hc hg.1 hn)

/-- Alternative input: the fixed-time consequence of bridge descent, with the
original exponent and constants uniform in the initial measure and ratio. -/
theorem of_bridge {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hg : γ < 1)
    (br : ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : FM, lowerEvent K b μ ≤
      A * Real.exp (-a * moment μ 1 ^ (1-γ))) : Physical64 K := by
  obtain ⟨n,h⟩ := exists_nat_ge (64/(1-γ))
  have hn := (div_le_iff₀ (sub_pos.mpr hg)).mp h
  let L := (n.factorial:ℝ) / a^n
  have lp : 0 < L := by unfold L; positivity
  refine ⟨2^64 * (A*L), by positivity, ?_⟩
  intro b hb μ hz
  let z := Z μ
  let x := a*z^(1-γ)
  have pz : 0 < z := zero_lt_one.trans_le hz
  have px : 0 < x := by unfold x; positivity
  have zz : z^64 ≤ L * Real.exp x := by
    have zl := Real.rpow_le_rpow_of_exponent_le hz
      (show ((64:ℕ):ℝ) ≤ (1-γ)*n by push_cast; linarith)
    rw [Real.rpow_natCast,Real.rpow_mul_natCast pz.le] at zl
    apply zl.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp x px.le n) lp.le)
    unfold x L
    rw [mul_pow]
    have hp : 0 < (n.factorial:ℝ) := by positivity
    exact le_of_eq (by field_simp)
  change (1+z)^64 * lowerEvent K b μ.val ≤ _
  have up : (1+z)^64 ≤ 2^64 * (L*Real.exp x) := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+z ≤ 2*z by change 1 ≤ z at hz; linarith) 64).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left zz (by positivity)
  have q : lowerEvent K b μ.val ≤ A * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg,show -x = -a*z^(1-γ) by rw [neg_mul]]
    exact br b hb _
  refine (mul_le_mul up q measureReal_nonneg (by positivity)).trans_eq ?_
  have := Real.exp_pos x
  field_simp

end SHEUnified.Group10Drift
end

#check SHEUnified.Group10Drift.lowerEvent
#print axioms SHEUnified.Group10Drift.lowerEvent
#check SHEUnified.Group10Drift.CenteredBands
#print axioms SHEUnified.Group10Drift.CenteredBands
#check SHEUnified.Group10Drift.unscale
#print axioms SHEUnified.Group10Drift.unscale
#check SHEUnified.Group10Drift.physical_bands
#print axioms SHEUnified.Group10Drift.physical_bands
#check SHEUnified.Group10Drift.Physical64
#print axioms SHEUnified.Group10Drift.Physical64
#check SHEUnified.Group10Drift.of_bands
#print axioms SHEUnified.Group10Drift.of_bands
#check SHEUnified.Group10Drift.of_bridge
#print axioms SHEUnified.Group10Drift.of_bridge
