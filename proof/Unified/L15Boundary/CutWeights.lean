import Unified.L15Boundary.ChargeSquare

/-! The weighted success sum and the exact likelihood difference J_h
in the detection proof, prior to finite-scale separation. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEUnified.PairFive.Repair
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
universe w
variable {q H a β K A D α γ b c C c₂ p₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
    {μ : State}

variable {ξ R k : ℝ}

theorem detection_parameters {r₀ : ℝ} (strict : k + r₀ < 1)
    (scale : a = k + 1/2) (ha : 0 < a) :
    ∃ r β q H : ℝ, r₀ < r ∧ r < 1-k ∧ 2*a < β ∧ β < 3-2*r ∧
      2 < q ∧ a < H ∧ q*H < β := by
  obtain ⟨r,r1,r2⟩ := exists_between (show r₀ < 1-k by linarith)
  obtain ⟨β,b1,b2⟩ := exists_between (show 2*a < 3-2*r by linarith)
  obtain ⟨H,h1,h2⟩ := exists_between (show a < β/2 by linarith)
  have pos := ha.trans h1
  obtain ⟨q,q1,q2⟩ := exists_between (show 2 < β/H from (lt_div_iff₀ pos).mpr (by linarith))
  exact ⟨r,β,q,H,r1,r2,b1,b2,q1,h1,(lt_div_iff₀ pos).mp q2⟩

variable {U V L M : ℝ} {z : Stage.{u,w} q H a β K A D hq hk}
    {X : Paths.Process z.Ω} {θ : labels z.h → z.Ω → z.Ω}

theorem ReadCuts.weighted_success (cuts : ReadCuts z X θ c C U V) (hv : 0 < V)
    {m₀ : ℝ} (hm : 0 < m₀) :
    letI := z.m
    letI := z.pr
    letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
    let W := fun i => (z.d true i).w
    let S := fun x => ∑ i, W i x / z.h^a * (z.d true i).hit c C x
    m₀ ≤ (∫ x, ∑ i, W i x ∂z.P) →
      Integrable S z.P ∧ 0 < V*m₀ ∧ V*m₀ ≤ ∫ x, S x ∂z.P := by
  letI := z.m
  letI := z.pr
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  dsimp only
  intro mass
  obtain ⟨_,i,bound⟩ := cuts.first_moment
  exact ⟨i,mul_pos hv hm,(mul_le_mul_of_nonneg_left mass hv.le).trans bound⟩

set_option maxHeartbeats 3600000 in
theorem ReadCuts.likelihood_square (cuts : ReadCuts z X θ c C U V)
    (both : z.both c C L) (R : labels z.h → z.Ω → ℝ) :
    letI := z.m
    letI := z.pr
    letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
    (∀ i, (z.d false i).w = (z.d true i).w) →
    (∀ i, Measurable (R i)) → (∀ i, ∀ᵐ x ∂z.P, 0 ≤ R i x ∧ R i x ≤ M) →
    let J := fun x => ∑ i, (z.d true i).w x / z.h^a *
      (R i x * (z.d false i).hit c C x - (z.d true i).hit c C x)
    Integrable (fun x => (J x)^2) z.P ∧
    (∫ x, (J x)^2 ∂z.P) ≤ (M^2+1)*L := by
  letI := z.m
  letI := z.pr
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  dsimp only
  intro weights mr hr
  let S := fun sign i x => (z.d sign i).w x / z.h^a * (z.d sign i).hit c C x
  have meas : ∀ sign i, Measurable (S sign i) := by
    intro sign i
    let d := z.d sign i
    have mw : Measurable d.w := d.wm.mono (z.F.le _) le_rfl
    have mi : Measurable (d.hit c C) := measurable_const.indicator (cuts.meas sign i)
    exact (mw.div_const _).mul mi
  have nn : ∀ sign i, ∀ᵐ x ∂z.P, 0 ≤ S sign i x := by
    intro sign i
    let d := z.d sign i
    filter_upwards [d.wb] with x hx
    have hi : 0 ≤ d.hit c C x := by
      rcases d.hit_binary c C x with e|e <;> rw [e] <;> norm_num
    exact mul_nonneg (div_nonneg hx.1 (Real.rpow_nonneg z.hh.le _)) hi
  have bound := charge_square (meas false) (meas true) mr (nn false) (nn true) hr
    (both false) (both true)
  let J := fun x => ∑ i, (z.d true i).w x / z.h^a *
    (R i x * (z.d false i).hit c C x - (z.d true i).hit c C x)
  have eq : J = fun x => ∑ i, (R i x * S false i x - S true i x) := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [S]
    rw [weights i]
    ring
  change Integrable (fun x => (J x)^2) z.P ∧ (∫ x, (J x)^2 ∂z.P) ≤ (M^2+1)*L
  rw [eq]
  exact bound

end SHEUnified.PairFive.Restart
