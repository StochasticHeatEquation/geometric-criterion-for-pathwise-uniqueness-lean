import Unified.Local17.NormalizedSeminorm

/-!
The two auxiliary weights in normalized-resolvent-bounds-proof.tex at
25b7dffd.  Only the off-box part of the drift is needed in this induction.
This concerns normalized partial sums, independently of the geometric
iteration for Q_b on the separate geometry branch.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {E : Type*}

def weight (Y Z : E → ℝ) (p : ℝ) (m : ℕ) (x : E) :=
  Y x ^ p / (1 + Z x) ^ m

def mainWeight (Y Z : E → ℝ) := weight Y Z (1/4) 8
def auxWeight (Y Z : E → ℝ) (u : ℝ) := weight Y Z u 12

def box (Y Z : E → ℝ) (M : ℝ) : Set E := {x | Y x ≤ M ∧ M⁻¹ ≤ Z x}

variable {Y Z : E → ℝ} {u M : ℝ}

theorem weight_pos (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (p : ℝ) (m : ℕ) (x : E) : 0 < weight Y Z p m x :=
  div_pos (Real.rpow_pos_of_pos (hy x) _) (pow_pos (by linarith [hz x]) _)

theorem weight_le (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (p : ℝ) (m : ℕ) (x : E) : weight Y Z p m x ≤ Y x ^ p :=
  div_le_self (Real.rpow_nonneg (hy x).le _)
    (one_le_pow₀ (le_add_of_nonneg_right (hz x)))

theorem weight_box_lower (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x) (hm : 0 < M)
    (hu : 0 ≤ u) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ box Y Z M, c ≤ weight Y Z u m x := by
  have hp : 0 < Real.sqrt 128 := by positivity
  refine ⟨(M⁻¹ / Real.sqrt 128) ^ u / (1 + Real.sqrt 128 * M) ^ m, by positivity, ?_⟩
  rintro x ⟨yx, zx⟩
  have b : M⁻¹ / Real.sqrt 128 ≤ Y x := (div_le_iff₀' hp).mpr (zx.trans (hyz x))
  have z := (hyz x).trans (mul_le_mul_of_nonneg_left yx hp.le)
  unfold weight
  have z0 := hz x
  have y0 := hy x
  gcongr

private theorem exp_polynomial {z : ℝ} (hz : 0 ≤ z) :
    (1 + z) ^ 13 * Real.exp (-z) ≤ Real.exp 1 * (Nat.factorial 13 : ℝ) := by
  have hf : 0 < (Nat.factorial 13 : ℝ) := by exact_mod_cast Nat.factorial_pos 13
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1+z)
    (show 0 ≤ 1 + z by linarith) 13)
  calc
    _ ≤ Real.exp (1 + z) * (Nat.factorial 13 : ℝ) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel_right]

theorem probe_le_aux (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, probe (Z x) ≤ A * auxWeight Y Z u x := by
  let k := 1 + Real.sqrt 128
  have hk : 1 ≤ k := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have kp := zero_lt_one.trans_le hk
  refine ⟨k * (Real.exp 1 * (Nat.factorial 13 : ℝ)), by positivity, ?_⟩
  intro x
  have yp := hy x
  have zn := hz x
  have yu := Real.rpow_pos_of_pos yp u
  have z1 : 1 ≤ 1 + Z x := le_add_of_nonneg_right zn
  have h : Z x ≤ k * Y x ^ u * (1 + Z x) := by
    rcases le_total (Y x) 1 with e|e
    · have b : Y x ≤ Y x ^ u := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge yp e hu.2
      exact (hyz x).trans ((mul_le_mul (le_add_of_nonneg_left zero_le_one) b yp.le kp.le).trans
        (le_mul_of_one_le_right (mul_nonneg kp.le yu.le) z1))
    · exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hk
          (Real.one_le_rpow e hu.1)))
  unfold auxWeight weight probe
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ k * Y x ^ u * (1 + Z x) * Real.exp (-Z x) * (1 + Z x) ^ 12 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) (by positivity)
    _ = k * Y x ^ u * ((1 + Z x) ^ 13 * Real.exp (-Z x)) := by ring
    _ ≤ _ := by
      rw [mul_right_comm k (Real.exp 1 * _)]
      exact mul_le_mul_of_nonneg_left (exp_polynomial zn) (mul_nonneg kp.le yu.le)

theorem main_le_aux_on_box (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x) (hm : 0 < M) (hu : 0 ≤ u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ box Y Z M, mainWeight Y Z x ≤ A * auxWeight Y Z u x := by
  obtain ⟨c, cp, low⟩ := weight_box_lower hy hz hyz hm hu 12
  refine ⟨M ^ (1/4 : ℝ) / c, by positivity, ?_⟩
  intro x hx
  calc
    _ ≤ Y x ^ (1/4 : ℝ) := weight_le hy hz _ _ _
    _ ≤ M ^ (1/4 : ℝ) := Real.rpow_le_rpow (hy x).le hx.1 (by norm_num)
    _ = M ^ (1/4 : ℝ) / c * c := (div_mul_cancel₀ _ cp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (low x hx) (by positivity)

theorem ratio_aux (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x) (u : ℝ) (x : E) :
    auxWeight Y Z u x ≤ Y x ^ (u - 1/4) * mainWeight Y Z x := by
  have yp := hy x
  have zn := hz x
  rw [auxWeight, mainWeight, weight, weight, ← mul_div_assoc, ← Real.rpow_add yp,
    sub_add_cancel]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg yp.le _)
    (by positivity) (pow_le_pow_right₀ (le_add_of_nonneg_right zn) (by decide))

variable [MeasurableSpace E] {P : Kernel E E} {V W J : E → ℝ} {q r : ℝ}

theorem normalized_domination {K : Set E} (hq : 0 ≤ q) (hr : q < r)
    (hv : ∀ x, 0 < V x) (hw : ∀ x, 0 ≤ W x) (hj : ∀ x, 0 ≤ J x)
    (hi : ∀ n x, Integrable ((act P)^[n] J) (P x)) (iw : ∀ x, Integrable W (P x))
    (hA : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, J x ≤ A * W x)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, V x ≤ B * W x)
    (drift : ∀ x ∉ K, act P W x ≤ q * W x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l D : ℝ) (h : E → ℝ), r < l → 1 ≤ D →
      HasWeightedNorm V h D → WeightedLimit V (sums P J l) h →
      ∀ x, (∀ n, normalize D (sums P J l n) x ≤ B * W x) ∧ normalize D h x ≤ B * W x := by
  obtain ⟨A, a0, ja⟩ := hA
  obtain ⟨b, b0, vb⟩ := hB
  have rp := hq.trans_lt hr
  have pos := sub_pos.mpr ((div_lt_one rp).mpr hr)
  let B := max b (A / (1 - q / r))
  have bb : b ≤ B := le_max_left _ _
  have bp := b0.trans bb
  have step : A + r⁻¹ * (B * q) ≤ B := by
    have h := (div_le_iff₀ pos).mp (show A / (1 - q / r) ≤ B from le_max_right _ _)
    rw [div_eq_mul_inv] at h
    linarith
  refine ⟨B, bp, ?_⟩
  intro l D h hl hd hn lim
  have pt := lim.pointwise hv
  have lp := rp.trans hl
  have dp := zero_lt_one.trans_le hd
  let f := fun n => normalize D (sums P J l n)
  have all (n : ℕ) (x : E) : f n x ≤ B * W x := by
    induction n generalizing x with
    | zero => simpa [f, normalize, sums] using mul_nonneg bp (hw x)
    | succ n ih =>
      by_cases hx : x ∈ K
      · obtain ⟨_, le, vm⟩ := normalized_bounds hv hj lp dp hn pt (n+1) x
        exact le.trans (vm.trans ((vb x hx).trans (mul_le_mul_of_nonneg_right bb (hw x))))
      have hP : act P (f n) x ≤ B * (q * W x) := by
        calc
          _ ≤ ∫ y, B * W y ∂P x := integral_mono_of_nonneg
            (ae_of_all _ fun y => (normalized_bounds hv hj lp dp hn pt n y).1)
            ((iw x).const_mul B) (ae_of_all _ ih)
          _ = B * act P W x := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (drift x hx) bp
      change normalize D (sums P J l (n+1)) x ≤ _
      rw [normalized_succ hi]
      calc
        _ ≤ A * W x + r⁻¹ * (B * (q * W x)) := add_le_add
          ((div_le_self (hj x) hd).trans (ja x))
          ((mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr lp.le)).trans
            (mul_le_mul_of_nonneg_right (inv_anti₀ rp hl.le)
              (mul_nonneg bp (mul_nonneg hq (hw x)))))
        _ = (A + r⁻¹ * (B * q)) * W x := by ring
        _ ≤ B * W x := mul_le_mul_of_nonneg_right step (hw x)
  intro x
  exact ⟨fun n => all n x, le_of_tendsto ((pt x).div_const D) (.of_forall fun n => all n x)⟩

end Unified.Local17
