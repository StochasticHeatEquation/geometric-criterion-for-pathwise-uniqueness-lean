import Unified.L15Boundary.CutWeights

/-! A strictly positive deficit at the original return exponent is
needed only on the separation side. The endpoint αγ = 1 is included. -/
open MeasureTheory Set SheTheorem Unified
open SHEUnified.PairFive.Restart
noncomputable section
namespace SHEUnified.PairFive.Separate

def power (α γ : ℝ) := (3-α)/(2*(α-α*γ))

structure Schedule (k ρ r β H q : ℝ) : Prop where
  rho_lt : ρ < r
  strict : r < 1-k
  half : r < 1/2
  lower : 2*(k+1/2) < β
  upper : β < 3-2*r
  qlarge : 2 < q
  gap : k+1/2 < H
  product : q*H < β

theorem power_lower {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    1/2 ≤ power α γ := by
  have hp : 0 < α := zero_lt_one.trans ha.1
  have gt : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right hp hg.2)
  have ge : 1 ≤ α*γ := (div_le_iff₀' hp).mp hg.1
  unfold power
  rw [le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))]
  linarith [ha.2]

theorem exists_schedule_iff {α γ ρ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    (∃ r β H q, Schedule (power α γ) ρ r β H q) ↔ power α γ + ρ < 1 := by
  constructor
  · rintro ⟨r,β,H,q,h⟩
    linarith [h.rho_lt,h.strict]
  · intro strict
    have lb := power_lower ha hg
    obtain ⟨r,β,q,H,r1,r2,b1,b2,qp,hp,gap⟩ :=
      detection_parameters (a := power α γ+1/2) strict rfl (by linarith)
    exact ⟨r,β,H,q,r1,r2,by linarith,b1,b2,qp,hp,gap⟩

theorem no_schedule_at_equality {α γ ρ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (he : power α γ + ρ = 1) :
    ¬ ∃ r β H q, Schedule (power α γ) ρ r β H q :=
  fun h => he.not_lt ((exists_schedule_iff ha hg).mp h)

end SHEUnified.PairFive.Separate
