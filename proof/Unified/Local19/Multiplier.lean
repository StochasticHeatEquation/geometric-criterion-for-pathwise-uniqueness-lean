import Unified.Local19.Envelope

/-! Source: 25b7dffd, cert-data.tex and cert-envelope-proof.tex.
At fixed amplitude and fixed second real parameter, the first nine F's
are B − T(DB), the remaining eight are J. The coefficient families here
are the multipliers AFTER cancelling (1−β)c = d and fixing the branch
of a on the box. Their complex bounds are inputs, not real-axis bounds. -/

noncomputable section
open Finset Metric

namespace Unified.Local19

variable {s : Set ℝ} {b M : ℝ} {n : ℕ}

/-- The extensions of all coefficients on one disc have a common ℓ¹ bound. -/
def MultiplierDiscs (s : Set ℝ) (a : Fin n → ℝ → ℝ) (b L : ℝ) : Prop :=
  ∀ x ∈ s, ∃ A : Fin n → ℂ → ℂ,
    (∀ i, AnalyticOnNhd ℂ (A i) (ball (x : ℂ) b)) ∧
    (∀ z ∈ ball (x : ℂ) b, ∑ i, ‖A i z‖ ≤ L) ∧
    ∀ y ∈ s, (y : ℂ) ∈ ball (x : ℂ) b → ∀ i, A i y = (a i y : ℂ)

theorem disc_linear_combination {a F : Fin n → ℝ → ℝ} {L : ℝ}
    (hM : 0 ≤ M) (ha : MultiplierDiscs s a b L) (hf : ∀ i, DiscBound s (F i) b M) :
    DiscBound s (fun y => ∑ i, a i y * F i y) b (L * M) := by
  intro x hx
  obtain ⟨A, hA, hnorm, hreal⟩ := ha x hx
  choose G hG hbound he using fun i => hf i x hx
  refine ⟨fun z => ∑ i, A i z * G i z, ?_, ?_, ?_⟩
  · intro z hz
    exact univ.analyticAt_fun_sum (fun i _ => (hA i z hz).mul (hG i z hz))
  · intro z hz
    calc
      _ ≤ ∑ i, ‖A i z * G i z‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖A i z‖ * M := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound i z hz) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hnorm z hz) hM
  · intro y hy hy'
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by rw [hreal y hy hy' i, he i y hy hy', Complex.ofReal_mul]

theorem disc_resolvent {B : ℝ} {T : ℝ → ℝ}
    (hB : |B| ≤ M) (hT : DiscBound s T b (24 * M)) :
    DiscBound s (fun y => B - T y) b (25 * M) := by
  intro x hx
  obtain ⟨G, hg, hnorm, he⟩ := hT x hx
  refine ⟨fun z => (B : ℂ) - G z, fun z hz => analyticAt_const.sub (hg z hz), ?_, ?_⟩
  · intro z hz
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hnorm z hz]
  · intro y hy hy'
    change (B : ℂ) - G y = ((B - T y : ℝ) : ℂ)
    rw [he y hy hy', Complex.ofReal_sub]

/-- Data for one P component along a parameter axis. The coefficient
functions can depend on that parameter, but the controls do not. -/
structure AxisData (s : Set ℝ) (b M : ℝ) (f : ℝ → ℝ) where
  B : Fin 9 → ℝ
  J : Fin 8 → ℝ
  T : Fin 9 → ℝ → ℝ
  a : Fin 9 → ℝ → ℝ
  d : Fin 8 → ℝ → ℝ
  boundB : ∀ i, |B i| ≤ M
  boundJ : ∀ i, |J i| ≤ M
  kernel : ∀ i, DiscBound s (T i) b (24 * M)
  first : MultiplierDiscs s a b 250
  second : MultiplierDiscs s d b 40
  formula : ∀ y ∈ s, f y =
    (∑ i, a i y * (B i - T i y)) + ∑ i, d i y * J i

theorem AxisData.disc {f : ℝ → ℝ} (r : AxisData s b M f) (hM : 0 ≤ M) :
    DiscBound s f b (2 ^ 14 * M) := by
  have hR := disc_linear_combination (F := fun i y => r.B i - r.T i y)
    (by positivity : 0 ≤ 25 * M) r.first (fun i => disc_resolvent (r.boundB i) (r.kernel i))
  have hJ := disc_linear_combination (F := fun i _ => r.J i) hM r.second (by
    intro i x _
    refine ⟨fun _ => (r.J i : ℂ), fun _ _ => analyticAt_const, ?_, fun _ _ _ => rfl⟩
    intro z _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact r.boundJ i)
  intro x hx
  obtain ⟨R, hr, hnr, her⟩ := hR x hx
  obtain ⟨J, hj, hnj, hej⟩ := hJ x hx
  refine ⟨fun z => R z + J z, fun z hz => (hr z hz).add (hj z hz), ?_, ?_⟩
  · intro z hz
    exact (norm_add_le _ _).trans ((add_le_add (hnr z hz) (hnj z hz)).trans (by linarith))
  · intro y hy hy'
    change R y + J y = (f y : ℂ)
    rw [her y hy hy', hej y hy hy', r.formula y hy, Complex.ofReal_add]

theorem parameter_discs_of_axes {X Y : Panel} {F : ℝ → ℝ → ℝ} (hM : 0 ≤ M)
    (ax : ∀ y ∈ Y.interval, AxisData X.interval 0.28 M (fun x => F x y))
    (ay : ∀ x ∈ X.interval, AxisData Y.interval 0.8 M (F x)) :
    ParameterDiscs X Y F (2 ^ 14 * M) :=
  ⟨fun y hy => (ax y hy).disc hM, fun x hx => (ay x hx).disc hM⟩

end Unified.Local19
