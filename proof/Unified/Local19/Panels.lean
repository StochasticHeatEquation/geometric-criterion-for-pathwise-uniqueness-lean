import Unified.Local19.Envelope

/-! Source: 25b7dffd, cert-envelope{,-proof}.tex and amplitude-panel-error.
On a positive panel the exact degree-19 part is reproduced. Only the
nine transforms carry amplitude and table errors. At panel zero we keep
the real variation error separate from parameter interpolation. -/

noncomputable section
open Polynomial Finset Real

namespace Unified.Local19

def ampTolerance : ℝ := 7 / 10 ^ 14

def envelope (X Y : Panel) (M t : ℝ) : ℝ :=
  32768 * M * ((X.width / 1.12) ^ X.n + X.cost * (Y.width / 3.2) ^ Y.n) +
    12 * M * X.cost * Y.cost * (ampTolerance + 7 * t)

variable {V X Y : Panel} {x y v M t : ℝ}

theorem amplitude_factor (hV : V.n = 22) : V.factor ≤ 7 := by
  norm_num [Panel.factor, hV, Real.sqrt_le_iff]

/-- The actual disc alternatives in the amplitude proof. The width conditions
are the geometric panel rule below 1/2 and the fixed width above it. -/
def AmplitudeDiscs (V : Panel) (T : ℝ → ℝ) (M : ℝ) : Prop :=
  (0 < V.lo ∧ V.width ≤ V.lo / 2 ∧
    DiscBound V.interval T (2 * V.lo / 3) ((27 / 20) ^ 19 * M)) ∨
  (V.width ≤ 1 / 10 ∧ DiscBound V.interval T (3 / 20) ((13 / 10) ^ 19 * M))

theorem amplitude_error_margin (hV : V.n = 22) (hM : 0 ≤ M) {T : ℝ → ℝ}
    (hT : AmplitudeDiscs V T M) (hv : v ∈ V.interval) :
    ∃ e < ampTolerance, |T v - V.apply T v| ≤ e * M := by
  have hw := V.width_pos
  rcases hT with ⟨hl, hd, ht⟩ | ⟨hd, ht⟩
  · have he := V.fit_error (by positivity) (by positivity) ht hv
    have hr : V.width / (4 * (2 * V.lo / 3)) ≤ 3 / 16 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [hV] at he
    refine ⟨2 * (27 / 20) ^ 19 * (3 / 16) ^ 22, by norm_num [ampTolerance], ?_⟩
    refine he.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr 22) (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  · have he := V.fit_error (by norm_num) (by positivity) ht hv
    have hr : V.width / (4 * (3 / 20)) ≤ 1 / 6 :=
      (div_le_iff₀ (by norm_num)).mpr (by linarith)
    rw [hV] at he
    refine ⟨2 * (13 / 10) ^ 19 * (1 / 6) ^ 22, by norm_num [ampTolerance], ?_⟩
    refine he.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr 22) (by positivity)).trans ?_)
    exact le_of_eq (by ring)

theorem amplitude_error (hV : V.n = 22) (hM : 0 ≤ M) {T : ℝ → ℝ}
    (hT : AmplitudeDiscs V T M) (hv : v ∈ V.interval) :
    |T v - V.apply T v| ≤ ampTolerance * M := by
  obtain ⟨e, he, herr⟩ := amplitude_error_margin hV hM hT hv
  exact herr.trans (mul_le_mul_of_nonneg_right he.le hM)

theorem amplitude_error_strict (hV : V.n = 22) (hM : 0 < M) {T : ℝ → ℝ}
    (hT : AmplitudeDiscs V T M) (hv : v ∈ V.interval) :
    |T v - V.apply T v| < ampTolerance * M := by
  obtain ⟨e, he, herr⟩ := amplitude_error_margin hV hM.le hT hv
  exact herr.trans_lt (mul_lt_mul_of_pos_right he hM)

theorem amplitude_error_zero (hV : V.n = 22) {T : ℝ → ℝ}
    (hT : AmplitudeDiscs V T 0) (hv : v ∈ V.interval) : T v = V.apply T v := by
  have h := amplitude_error hV le_rfl hT hv
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem amplitude_table_error (hV : V.n = 22) (hM : 0 ≤ M) (ht : 0 ≤ t)
    {T : ℝ → ℝ} (hT : AmplitudeDiscs V T M) (d : Fin V.n → ℝ)
    (hd : ∀ k, |T (V.point k) - d k| ≤ t * M) (hv : v ∈ V.interval) :
    |T v - V.fit d v| ≤ M * (ampTolerance + 7 * t) := by
  have he := V.fit_perturb (amplitude_factor hV) (mul_nonneg ht hM) (T ∘ V.point) d hd hv
  refine (abs_sub_le _ (V.apply T v) _).trans ?_
  exact (add_le_add (amplitude_error hV hM hT hv) he).trans_eq (by ring)

theorem fit_combination (V : Panel) (P : ℝ[X]) (hp : P.natDegree < V.n)
    (a : Fin 9 → ℝ) (d : Fin 9 → Fin V.n → ℝ) (v : ℝ) :
    V.fit (fun k => P.eval (V.point k) + ∑ j, a j * d j k) v =
      P.eval v + ∑ j, a j * V.fit (d j) v := by
  have h := V.fit_exact P hp v
  unfold Panel.apply at h
  rw [V.fit_sum] at h
  simp only [Function.comp_apply] at h
  rw [V.fit_sum]
  simp_rw [mul_add, sum_add_distrib, h, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [V.fit_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Exact real decomposition of one component at one real parameter pair.
The signs of the transforms are included in a. This states explicitly which
part of the coefficient inspection and table analysis is still needed. -/
structure Component (V : Panel) (M t : ℝ) where
  P : ℝ[X]
  degree : P.natDegree ≤ 19
  a : Fin 9 → ℝ
  mass : ∑ j, |a j| ≤ 12
  T : Fin 9 → ℝ → ℝ
  discs : ∀ j, AmplitudeDiscs V (T j) M
  data : Fin 9 → Fin V.n → ℝ
  table : ∀ j k, |T j (V.point k) - data j k| ≤ t * M

def Component.exactValue (c : Component V M t) (v : ℝ) : ℝ :=
  c.P.eval v + ∑ j, c.a j * c.T j v

def Component.samples (c : Component V M t) (k : Fin V.n) : ℝ :=
  c.P.eval (V.point k) + ∑ j, c.a j * c.data j k

theorem component_error (hV : V.n = 22) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (c : Component V M t) (hv : v ∈ V.interval) :
    |c.exactValue v - V.fit c.samples v| ≤ 12 * M * (ampTolerance + 7 * t) := by
  have hp : c.P.natDegree < V.n := by rw [hV]; exact lt_of_le_of_lt c.degree (by decide)
  unfold Component.exactValue Component.samples
  rw [fit_combination V c.P hp, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |c.a j * c.T j v - c.a j * V.fit (c.data j) v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |c.a j| * (M * (ampTolerance + 7 * t)) := by
      apply sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (amplitude_table_error hV hM ht (c.discs j) _ (c.table j) hv) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, mul_assoc (12 : ℝ)]
      exact mul_le_mul_of_nonneg_right c.mass (by unfold ampTolerance; positivity)

theorem positive_panel_envelope (hV : V.n = 22) (hM : 0 ≤ M) (ht : 0 ≤ t)
    {F : ℝ → ℝ → ℝ} (hf : ParameterDiscs X Y F (2 ^ 14 * M))
    (c : Fin X.n → Fin Y.n → Component V M t)
    (hc : ∀ i j, F (X.point i) (Y.point j) = (c i j).exactValue v)
    (hx : x ∈ X.interval) (hy : y ∈ Y.interval) (hv : v ∈ V.interval) :
    |F x y - fit2 X Y (fun i j => V.fit (c i j).samples v) x y| ≤ envelope X Y M t := by
  have herr (i : Fin X.n) (j : Fin Y.n) :
      |F (X.point i) (Y.point j) - V.fit (c i j).samples v| ≤
        12 * M * (ampTolerance + 7 * t) := by
    rw [hc]; exact component_error hV hM ht _ hv
  refine (parameter_error (by positivity) hf X.factor_le_cost Y.factor_le_cost
    (E := 12 * M * (ampTolerance + 7 * t)) (by unfold ampTolerance; positivity)
    _ herr hx hy).trans_eq ?_
  unfold envelope
  ring

theorem zero_panel_envelope (hM : 0 ≤ M) {F₀ : ℝ → ℝ → ℝ}
    (hf : ParameterDiscs X Y F₀ (2 ^ 14 * M))
    (hx : x ∈ X.interval) (hy : y ∈ Y.interval) {value variation : ℝ}
    (hv : |value - F₀ x y| ≤ variation) :
    |value - fit2 X Y (fun i j => F₀ (X.point i) (Y.point j)) x y| ≤
      variation + 32768 * M *
        ((X.width / 1.12) ^ X.n + X.cost * (Y.width / 3.2) ^ Y.n) := by
  refine (abs_sub_le _ (F₀ x y) _).trans (add_le_add hv ?_)
  refine (parameter_error (by positivity) hf X.factor_le_cost Y.factor_le_cost
    (E := 0) le_rfl _ (fun _ _ => by simp) hx hy).trans_eq ?_
  ring

end Unified.Local19
