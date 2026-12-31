import Unified.VisitPair.Actual
import Unified.ManyLog.Physical

/-! The V8 observation rectangle on the actual sampling pair.  The pair
includes a common input, the two regularized equations and original mass.
We expose the threshold in E independently of the ordinary constant. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology

namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)

universe w
variable {α γ h u H C₂ c C e : ℝ}

/-- No division by the mass at the restart. -/
theorem initial_increment (p : ManyLog.Pair.{w} α γ) : total p.inc = p.m := by
  have h : total (p.base + p.inc) - total p.base = p.m := p.initial_mass
  rwa [total_add,add_sub_cancel_left] at h

/-- A at t−h, with the size bias taken at the end of the original horizon. -/
def ancestor (p : ManyLog.Pair.{w} α γ) (h u H C₂ : ℝ) : ℝ :=
  bracket fun q =>
    let s := s₀ h q.1
    ∫ ω in {ω | heat ((2*H+4)*u) q.2 (p.Y s ω) ≤ C₂*u^(powerIndex α γ)},
      piB p.X p.Y s (ball q.2 (Real.sqrt u)) ω ∂p.Q

/-- E at t−h+u.  The lower path occurs in both restrictions. -/
def observed (p : ManyLog.Pair.{w} α γ) (h u H c₀ C₀ : ℝ) : ℝ :=
  bracket fun q =>
    let s := s₁ h u q.1
    let B := ball q.2 (Real.sqrt u)
    ∫ ω in {ω | heat (H*u) q.2 (p.Y s ω) ≤ C₀*u^(powerIndex α γ) ∧
        c₀ * u^(powerIndex α γ+1/2) ≤ mass B (p.Y s ω)},
      piB p.X p.Y s B ω ∂p.Q

/-- The density is a true martingale and Q uses that same density. -/
theorem bias_identity (p : ManyLog.Pair.{w} α γ) :
    Martingale (M p.X p.Y) p.F p.P ∧ Martingale p.D p.F p.P ∧
    IsProbabilityMeasure p.Q ∧
    ∀ (s : ℝ≥0), s ≤ 2 → ∀ A : Set p.Ω, MeasurableSet[p.F s] A →
      ∀ B : Set ℝ, MeasurableSet B →
        (∫ ω in A, Z p.X p.Y s B ω ∂p.P) =
          p.m * ∫ ω in A, piB p.X p.Y s B ω ∂p.Q := by
  have a := pair_of_paths (b:=p.coef) p.upper p.lower
  rw [initial_increment] at a
  refine ⟨a.mart, p.martingale, ?_, fun _ hs _ ha _ hb => project_ball a p.m_pos hs ha hb⟩
  exact Bias.probability p.martingale (ratio_nonneg a.ord p.m_pos) p.initial 2

/-- The two discarded events and the normalized deterministic error. -/
def cost (p : ManyLog.Pair.{w} α γ) (u c e : ℝ) : ℝ :=
  let W := u ^ (powerIndex α γ+1/2)
  c * p.Q.real (exceed p.X p.Y W) +
    p.Q.real (exceed p.X p.Y (c/2*W)) + W*e/p.m

theorem cost_nonneg (p : ManyLog.Pair.{w} α γ) (hu : 0 < u) (hc : 0 < c) (he : 0 ≤ e) :
    0 ≤ cost p u c e :=
  add_nonneg (add_nonneg (mul_nonneg hc.le measureReal_nonneg) measureReal_nonneg)
    (div_nonneg (mul_nonneg (weight_pos hu _).le he) p.m_pos.le)

theorem cost_tendsto {p : ℕ → ManyLog.Pair.{w} α γ} {ε : ℕ → ℝ}
    (hu : 0 < u) (hc : 0 < c)
    (rate : Tendsto (fun n => ε n / (p n).m) atTop (𝓝 0))
    (tail : ManyLog.MaxSmall p) :
    Tendsto (fun n => cost (p n) u c (ε n)) atTop (𝓝 0) := by
  have hw := weight_pos hu (powerIndex α γ)
  exact loss_rate c (weight u (powerIndex α γ)) rate (tail _ hw)
    (tail _ (mul_pos (half_pos hc) hw))

/-- The original mass scale and the threshold c/2 are definitional in
the grid inequality once the original starting mass is identified. -/
theorem use_grid (p : ManyLog.Pair.{w} α γ)
    (g : gridClaim p.P p.X p.Y (total p.inc) h u (powerIndex α γ) H C₂ C c e) :
    c * ancestor p h u H C₂ - cost p u c e ≤ observed p h u H (c/2) C := by
  rw [initial_increment] at g
  exact g

end Unified.VisitPair.FirstSampling
