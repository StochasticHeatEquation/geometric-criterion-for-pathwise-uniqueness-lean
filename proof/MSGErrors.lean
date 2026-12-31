import Unified.ManyLog.Requests
import L36ManyFirst

/- The two lists of errors in the manuscript, written without profiles.
   The ordinary law and its coefficient are part of the quantified data.
   Every tolerance is relative to the original positive sampling mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}

open G23.Sampling (Within zoom)
open ManyLog (Ordinary Windows Data Sampling exponentA h band)

def loss (o : Ordinary.{w} α γ) (L v r z y δ : ℝ) : Prop :=
  let F := ∫ ω, Real.exp (-(ManyLog.ball (o.lowerAt v ω) y r / z)) ∂o.P
  let F' := ∫ ω, Real.exp (-(ManyLog.ball (o.upperAt v ω) y r / z)) ∂o.P
  F - F' ≤ F * (L*v^(-exponentA α γ)*(o.inc.mass:ℝ)+δ)

def Terminals (L : ℝ) (N : ℕ) (p : ℕ → ManyLog.Pair.{w} α γ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℕ, 3 ≤ j → j ≤ N →
    ∀ y : ℝ, |y| ≤ 1 → ∀ o : Ordinary.{w} α γ,
      o.realizes (p n).coef.ξ (p n).coef.A →
      loss o L (h j) (Real.sqrt (h N)) ((h N)^exponentA α γ) y (ε*(p n).m)

def Visits (d : Data α γ) (W : Windows) (N : ℕ) (p : ℕ → ManyLog.Pair.{w} α γ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ∈ band N,
    ∀ x : ℝ, |x| ≤ 2 → ∀ o : Ordinary.{w} α γ,
      o.realizes ((p n).coef.ξ/(W.u i)^powerIndex α γ) (zoom (W.u i) x (p n).coef.A) →
      (o.origin W → W.first*(o.inc.mass:ℝ) - ε*(p n).m ≤ o.firstObs W) ∧
      (o.secondStart W → ∀ l < W.J d i,
        W.second*W.ht d i*(o.inc.mass:ℝ) - ε*(p n).m ≤ o.secondObs W (W.dur d i l) (W.ht d i))

/-- The translated ball specializations of the ordinary short-Laplace lemma. -/
def ShortBalls (α γ L : ℝ) : Prop :=
  ∀ v r z : ℝ, 0 < v → 0 < r → 0 < z →
    ∀ ε : ℝ, 0 < ε → ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ o : Ordinary.{w} α γ, Within δ R o.coef.ξ o.coef.A →
      ∀ y : ℝ, |y| ≤ 2 → loss o L v r z y ε

variable {W : Windows} {v r z y δ : ℝ} {o : Ordinary.{w} α γ}

theorem lap_error (hv : 0 < v) (hd : 0 ≤ δ) (hl : loss o W.lap v r z y δ) :
    |o.lapErr W v r z y| ≤ δ := by
  let F := ∫ ω, Real.exp (-(ManyLog.ball (o.lowerAt v ω) y r / z)) ∂o.P
  let F' := ∫ ω, Real.exp (-(ManyLog.ball (o.upperAt v ω) y r / z)) ∂o.P
  let b := W.lap*v^(-exponentA α γ)*(o.inc.mass:ℝ)
  change F-F' ≤ F*(b+δ) at hl
  change |max 0 ((F-F')/F-b)| ≤ δ
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le hd
  have nf : 0 ≤ F := integral_nonneg fun _ => (Real.exp_pos _).le
  rcases nf.eq_or_lt with h0|hp
  · have nb : 0 ≤ b := mul_nonneg (mul_nonneg W.lap_pos.le
      (Real.rpow_nonneg hv.le _)) (NNReal.coe_nonneg _)
    rw [← h0,div_zero]
    exact (sub_nonpos.mpr nb).trans hd
  rw [sub_le_iff_le_add,div_le_iff₀ hp,add_comm δ,mul_comm _ F]
  exact hl

theorem short_profiles (sh : ShortBalls.{w} α γ W.lap) :
    ∀ v r z : ℝ, 0 < v → 0 < r → 0 < z → ManyLog.Short.{w} α γ W v r z := by
  intro v r z hv hr hz ε hε
  obtain ⟨δ,R,hδ,hR,h⟩ := sh v r z hv hr hz ε hε
  exact ⟨δ,R,hδ,hR,fun o ho y hy => lap_error hv hε.le (h o ho y hy)⟩

theorem scaled_bound {m ε a : ℝ} (hm : 0 < m) (he : 0 < ε) (ha : |a| ≤ ε/2*m) :
    |1*a/m| < ε := by
  rw [one_mul,abs_div,abs_of_pos hm]
  exact ((div_le_iff₀ hm).mpr ha).trans_lt (half_lt_self he)

theorem visit_bound {m ε a b : ℝ} (hm : 0 < m) (he : 0 < ε) (h : a - ε/2*m ≤ b) :
    |1*max 0 (a-b)/m| < ε := by
  apply scaled_bound hm he
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (mul_pos (half_pos he) hm).le (sub_le_comm.mp h)

variable {d : Data α γ} {e : ManyLog.Errors.{w} α γ W} {N : ℕ}
    {p : ℕ → ManyLog.Pair.{w} α γ}

theorem terminal_profiles (hT : Terminals W.lap N p) : ManyLog.Small p (e.terminals N) := by
  intro ε hε
  filter_upwards [hT _ (half_pos hε)] with n hn
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hj' : 3 ≤ j ∧ j ≤ N := by simp at hj; omega
  intro o y hy ho
  change o.coef.ξ = (p n).coef.ξ / (1:ℝ)^powerIndex α γ ∧
    zoom 1 y o.coef.A = zoom 1 y (p n).coef.A at ho
  have same : o.realizes (p n).coef.ξ (p n).coef.A := by
    refine ⟨by simpa using ho.1,?_⟩
    ext x
    simpa [zoom] using Set.ext_iff.mp ho.2 (x-y)
  have hl := hn j hj'.1 hj'.2 y hy o same
  exact scaled_bound (p n).m_pos hε (lap_error (by unfold h; positivity)
    (mul_pos (half_pos hε) (p n).m_pos).le hl)

theorem grid_profiles (hT : Terminals W.lap N p) (hV : Visits d W N p) :
    ManyLog.Small p (e.many d N) := by
  intro ε hε
  filter_upwards [terminal_profiles (e:=e) hT ε hε,hV _ (half_pos hε)] with n h₁ h₂
  intro q hq
  rcases List.mem_append.mp hq with ha|ha
  · exact h₁ q ha
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp ha
  have hv := h₂ i (Finset.mem_toList.mp hi)
  rcases List.mem_cons.mp hq with rfl|hl
  · intro o x hx ho
    exact visit_bound (p n).m_pos hε ((hv x hx o ho.1).1 ho.2)
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hl
  intro o x hx ho
  exact visit_bound (p n).m_pos hε ((hv x hx o ho.1).2 ho.2 l l.isLt)

end Unified.ManySamples
