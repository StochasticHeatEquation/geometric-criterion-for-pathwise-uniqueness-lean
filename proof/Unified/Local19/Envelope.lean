import Unified.Local19.Certificate
import Mathlib.Tactic.NormNum

/-! Sources: 25b7dffd, cert-kernel.tex, cert-table{,-proof}.tex and
cert-envelope{,-proof}.tex. One disc at a time, with the other parameter
real. The table estimate is conditional on the analytic transform bound and
on the twenty real nodal errors. It does not assert the integer table test. -/

noncomputable section
open Finset Real

namespace Unified.Local19

/-- In each complex extension the other parameter is held real. -/
structure ParameterDiscs (X Y : Panel) (F : ℝ → ℝ → ℝ) (A : ℝ) : Prop where
  alongX : ∀ y ∈ Y.interval, DiscBound X.interval (fun x => F x y) 0.28 A
  alongY : ∀ x ∈ X.interval, DiscBound Y.interval (F x) 0.8 A

def fit2 (X Y : Panel) (d : Fin X.n → Fin Y.n → ℝ) (x y : ℝ) : ℝ :=
  X.fit (fun i => Y.fit (d i) y) x

variable {X Y : Panel} {F : ℝ → ℝ → ℝ} {A E Lx Ly x y M : ℝ}

theorem parameter_error (hA : 0 ≤ A) (hf : ParameterDiscs X Y F A)
    (hLx : X.factor ≤ Lx) (hLy : Y.factor ≤ Ly) (hE : 0 ≤ E)
    (d : Fin X.n → Fin Y.n → ℝ)
    (hd : ∀ i j, |F (X.point i) (Y.point j) - d i j| ≤ E)
    (hx : x ∈ X.interval) (hy : y ∈ Y.interval) :
    |F x y - fit2 X Y d x y| ≤
      2 * A * ((X.width / 1.12) ^ X.n + Lx * (Y.width / 3.2) ^ Y.n) + Lx * Ly * E := by
  have hLy' := Y.factor_nonneg.trans hLy
  have hwidth := Y.width_pos
  have hinner (i : Fin X.n) :
      |F (X.point i) y - Y.fit (d i) y| ≤
        2 * A * (Y.width / (4 * 0.8)) ^ Y.n + Ly * E :=
    Y.fit_with_error (by norm_num) hA (hf.alongY _ (X.point_mem i)) hLy hE (d i) (hd i) hy
  have he := X.fit_with_error (by norm_num) hA (hf.alongX y hy) hLx
    (E := 2 * A * (Y.width / (4 * 0.8)) ^ Y.n + Ly * E) (by positivity)
    (fun i => Y.fit (d i) y) hinner hx
  refine he.trans_eq ?_
  rw [show (4 : ℝ) * 0.28 = 1.12 by norm_num, show (4 : ℝ) * 0.8 = 3.2 by norm_num]
  ring

/-- The two fixed global parameter axes of the table, in increasing order. -/
def globalX : Panel := ⟨1 / 3, 1633 / 4000, 13, by norm_num, by decide⟩
def globalBeta : Panel := ⟨0, 1 / 2, 19, by norm_num, by decide⟩

def tableTolerance : ℝ := 1.55 / 10 ^ 12

/-- Passing from each of the twenty basis errors to a contracted nodal error. -/
theorem contracted_error (hM : 0 ≤ M) (c a d : Fin 20 → ℝ)
    (hc : ∀ k, |c k| ≤ M) (he : ∀ k, |a k - d k| ≤ 2 / 10 ^ 15) :
    |(∑ k, c k * a k) - ∑ k, c k * d k| ≤ 20 * M * (2 / 10 ^ 15) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k, |c k * a k - c k * d k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 20, M * (2 / 10 ^ 15) := by
      apply sum_le_sum
      intro k _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hc k) (he k) (abs_nonneg _) hM
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]; norm_num; ring

/-- The analytic part of cert-table, for each fixed positive panel and
amplitude node. Here d is already in real units, i.e. scaled by 2⁻⁵⁰. -/
theorem global_table_error (hM : 0 ≤ M)
    (hf : ParameterDiscs globalX globalBeta F (24 * M))
    (d : Fin globalX.n → Fin globalBeta.n → ℝ)
    (hd : ∀ i j, |F (globalX.point i) (globalBeta.point j) - d i j| ≤
      20 * M * (2 / 10 ^ 15))
    (hx : x ∈ globalX.interval) (hy : y ∈ globalBeta.interval) :
    |F x y - fit2 globalX globalBeta d x y| ≤ tableTolerance * M := by
  have hX : globalX.factor ≤ 5 := by norm_num [Panel.factor, globalX, Real.sqrt_le_iff]
  have hY : globalBeta.factor ≤ 7 := by norm_num [Panel.factor, globalBeta, Real.sqrt_le_iff]
  refine (parameter_error (by positivity) hf hX hY (by positivity) d hd hx hy).trans ?_
  have hnum : (48 : ℝ) * (((1633 / 4000 - 1 / 3) / 1.12) ^ 13 + 5 * (5 / 32) ^ 19)
        + 5 * 7 * 20 * (2 / 10 ^ 15) ≤ tableTolerance := by
    norm_num [tableTolerance]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hnum hM)
  change 2 * (24 * M) * (((1633 / 4000 - 1 / 3) / 1.12) ^ 13 +
    5 * ((1 / 2 - 0) / 3.2) ^ 19) + 5 * 7 * (20 * M * (2 / 10 ^ 15)) = _
  rw [show ((1 : ℝ) / 2 - 0) / 3.2 = 5 / 32 by norm_num]
  ring

/-- The supplied coefficients of a degree-19 Bernstein polynomial are
contracted against each table vector before applying the two global fits. -/
theorem global_table_contraction (hM : 0 ≤ M)
    (hf : ParameterDiscs globalX globalBeta F (24 * M))
    (c : Fin 20 → ℝ) (hc : ∀ k, |c k| ≤ M)
    (a d : Fin globalX.n → Fin globalBeta.n → Fin 20 → ℝ)
    (ha : ∀ i j, F (globalX.point i) (globalBeta.point j) = ∑ k, c k * a i j k)
    (he : ∀ i j k, |a i j k - d i j k| ≤ 2 / 10 ^ 15)
    (hx : x ∈ globalX.interval) (hy : y ∈ globalBeta.interval) :
    |F x y - fit2 globalX globalBeta (fun i j => ∑ k, c k * d i j k) x y| ≤
      tableTolerance * M := by
  refine global_table_error hM hf _ ?_ hx hy
  intro i j
  rw [ha]
  exact contracted_error hM c _ _ hc (he i j)

end Unified.Local19
