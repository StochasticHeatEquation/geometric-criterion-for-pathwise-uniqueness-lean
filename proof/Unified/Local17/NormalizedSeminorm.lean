import Unified.Local17.ResolventSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
25b7dffd, normalized-resolvent-bounds-proof.tex, first paragraph.
E is the nonzero state space. The extra point none represents zero in every
difference estimate. The parameter d is the weighted total variation distance
in the intended application, so the only comparison needed is |ΔZ| ≤ √128 d.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

def probe (z : ℝ) := z * Real.exp (-z)

theorem probe_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ probe z ∧ probe z ≤ z ∧ probe z ≤ 1 := by
  have h : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  exact ⟨mul_nonneg hz (Real.exp_pos _).le, mul_le_of_le_one_right hz h,
    (Real.mul_exp_neg_le_exp_neg_one z).trans (Real.exp_le_one_iff.mpr (by norm_num))⟩

private theorem probe_ordered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |probe a - probe b| ≤ b - a := by
  have h := probe_bounds ha
  have e : probe a * Real.exp (a-b) = a * Real.exp (-b) := by
    rw [probe, mul_assoc, ← Real.exp_add, show -a + (a-b) = -b by ring]
  have ee : 0 ≤ 1 - Real.exp (a-b) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab))
  apply abs_sub_le_iff.mpr
  constructor
  · calc
      _ ≤ probe a - a * Real.exp (-b) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le) _
      _ = probe a * (1 - Real.exp (a-b)) := by rw [mul_sub, mul_one, e]
      _ ≤ 1 - Real.exp (a-b) := mul_le_of_le_one_left ee h.2.2
      _ ≤ b - a := by linarith [Real.add_one_le_exp (a-b)]
  · calc
      _ ≤ b * Real.exp (-b) - a * Real.exp (-b) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hab)) ha) _
      _ = (b-a) * Real.exp (-b) := (sub_mul _ _ _).symm
      _ ≤ b - a := mul_le_of_le_one_right (sub_nonneg.mpr hab)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.trans hab)))

theorem probe_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |probe a - probe b| ≤ |a - b| := by
  rcases le_total a b with h|h
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]
    exact probe_ordered ha h
  · rw [abs_sub_comm (probe a), abs_of_nonneg (sub_nonneg.mpr h)]
    exact probe_ordered hb h

variable {E : Type*}

def extZero (f : E → ℝ) : Option E → ℝ
  | none => 0
  | some x => f x

def modulus (Y : E → ℝ) (d : Option E → Option E → ℝ) (θ : ℝ)
    (x y : Option E) : ℝ :=
  (1 + extZero Y x + extZero Y y) ^ (1 / 2 : ℝ) * d x y ^ θ

/-- Pairwise form of the seminorm bound, valid also on the diagonal. -/
def Osc (w : Option E → Option E → ℝ) (f : E → ℝ) (S : ℝ) : Prop :=
  ∀ x y, |extZero f x - extZero f y| ≤ S * w x y

theorem probe_osc {θ : ℝ} (ht : θ ∈ Ioo (0 : ℝ) 1)
    {Y Z : E → ℝ} (hy : ∀ x, 0 ≤ Y x) (hz : ∀ x, 0 ≤ Z x)
    {d : Option E → Option E → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (hZ : ∀ x y, |extZero Z x - extZero Z y| ≤ Real.sqrt 128 * d x y) :
    Osc (modulus Y d θ) (probe ∘ Z) (1 + Real.sqrt 128) := by
  have h₀ (x : Option E) : 0 ≤ extZero Z x := by cases x <;> simp [extZero, hz]
  have h₁ (x : Option E) : 0 ≤ extZero Y x := by cases x <;> simp [extZero, hy]
  have e (x : Option E) : extZero (probe ∘ Z) x = probe (extZero Z x) := by
    cases x <;> simp [extZero, probe]
  intro x y
  rw [e, e, modulus]
  have hxy : 1 ≤ (1 + extZero Y x + extZero Y y) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [h₁ x, h₁ y]) (by norm_num)
  have dd := Real.rpow_nonneg (hd x y) θ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left dd hxy) (by positivity : 0 ≤ 1 + Real.sqrt 128))
  rcases le_total (d x y) 1 with h|h
  · have le : d x y ≤ d x y ^ θ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (hd x y) h ht.1.le ht.2.le
    exact (probe_lipschitz (h₀ x) (h₀ y)).trans ((hZ x y).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) le (hd x y) (by positivity)))
  · obtain ⟨lo, _, hi⟩ := probe_bounds (h₀ x)
    obtain ⟨lo', _, hi'⟩ := probe_bounds (h₀ y)
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ :
      |probe (extZero Z x) - probe (extZero Z y)| ≤ 1).trans
      (one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_rpow h ht.1.le))

variable [MeasurableSpace E] {P : Kernel E E} {J V h : E → ℝ}
    {w : Option E → Option E → ℝ} {l D r : ℝ}

/-- The smoothing input written with arbitrary upper bounds on the two norms. -/
def Smoothing (P : Kernel E E) (V : E → ℝ) (w : Option E → Option E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ) (N S : ℝ),
    Measurable f → 0 ≤ N → 0 ≤ S → (∀ x, |f x| ≤ N * V x) →
    Osc w f S → Osc w (act P f) (ε * S + C * N)

private theorem osc_step {u v : E → ℝ} {A B : ℝ}
    (hJ : Osc w J A) (hu : Osc w (act P u) B)
    (hD : 1 ≤ D) (hr : 0 < r) (hl : r < l)
    (e : ∀ x, v x = J x / D + l⁻¹ * act P u x) :
    Osc w v (A + B / r) := by
  have e' (x) : extZero v x = extZero J x / D + l⁻¹ * extZero (act P u) x := by
    cases x <;> simp [extZero, e]
  intro x y
  rw [e', e', add_sub_add_comm, ← sub_div, ← mul_sub, add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div, abs_of_pos (zero_lt_one.trans_le hD)]
    exact (div_le_self (abs_nonneg _) hD).trans (hJ x y)
  · rw [abs_mul, abs_of_pos (inv_pos.mpr (hr.trans hl)), div_mul_eq_mul_div,
      ← inv_mul_eq_div]
    exact mul_le_mul (inv_anti₀ hr hl.le) (hu x y) (abs_nonneg _) (inv_nonneg.mpr hr.le)

theorem normalized_seminorm {A : ℝ} (hr : 0 < r) (hw : ∀ x y, 0 ≤ w x y)
    (hV : ∀ x, 0 < V x) (mJ : Measurable J) (hJ : ∀ x, 0 ≤ J x)
    (hi : ∀ n x, Integrable ((act P)^[n] J) (P x))
    (ha : 0 ≤ A) (hA : Osc w J A) (sm : Smoothing P V w) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (l D : ℝ) (h : E → ℝ), r < l → 1 ≤ D →
      HasWeightedNorm V h D → WeightedLimit V (sums P J l) h →
      (∀ n, Osc w (normalize D (sums P J l n)) S) ∧ Osc w (normalize D h) S := by
  obtain ⟨C, hc, smooth⟩ := sm (r/2) (half_pos hr)
  let S := 2 * (A + C / r)
  have s0 : 0 ≤ S := by unfold S; positivity
  refine ⟨S, s0, ?_⟩
  intro l D h hl hD hn lim
  have dp := zero_lt_one.trans_le hD
  have pt := lim.pointwise hV
  let u := fun n => normalize D (sums P J l n)
  have os (n) : Osc w (u n) S := by
    induction n with
    | zero =>
      have e (x) : extZero (u 0) x = 0 := by cases x <;> simp [u, extZero, normalize, sums]
      intro x y
      rw [e, e, sub_self, abs_zero]
      exact mul_nonneg s0 (hw x y)
    | succ n ih =>
      have bound (x) : |u n x| ≤ 1 * V x := by
        obtain ⟨lo, le, b⟩ := normalized_bounds hV hJ (hr.trans hl) dp hn pt n x
        rw [one_mul, abs_of_nonneg lo]
        exact le.trans b
      have ho := smooth (u n) 1 S ((measurable_sums mJ n).div_const D)
        zero_le_one s0 bound ih
      have e : A + (r/2 * S + C * 1) / r = S := by
        unfold S
        field_simp
        ring
      have hs := osc_step (v := u (n+1)) hA ho hD hr hl
        (normalized_succ hi l D n)
      rwa [e] at hs
  refine ⟨os, ?_⟩
  have t (x : Option E) :
      Tendsto (fun n => extZero (u n) x) atTop (𝓝 (extZero (normalize D h) x)) := by
    cases x with
    | none => exact tendsto_const_nhds
    | some x => exact (pt x).div_const D
  intro x y
  exact le_of_tendsto ((t x).sub (t y)).abs (.of_forall fun n => os n x y)

end Unified.Local17
