import QZTransform
import Unified.Theory07.Powers
import Mathlib.Algebra.Polynomial.Div

/-! Explicit data shared by the two certificate components.  The shift
of the exponent affects exactly the three A terms. -/
noncomputable section
open MeasureTheory Set Polynomial
namespace Unified.QuantZoom
open Theory07 (Density avg zeta phiZero gauss potential interaction kernel coupling diag)

structure Polys where
  S : ℝ[X]
  bB : ℝ[X]
  bF : ℝ[X]
  J : ℝ[X]
  P₀ : ℝ[X]
  degreeS : S.natDegree ≤ 17
  degreeB : bB.natDegree ≤ 17
  degreeF : bF.natDegree ≤ 17
  degreeJ : J.natDegree ≤ 17
  degreeP : P₀.natDegree ≤ 17
  zeroJ : J.eval 0 = 0

def Dens (n : ℝ → ℝ) : Prop := Density n ∧ Integrable (fun t => n t * t^2)

def ℓ : ℝ := 119/100
def shapeL : ℝ := 17/25

def A (j k τ : ℝ) (P : ℝ[X]) (v : ℝ) :=
  (k+τ) * R j k P v + k * d j k * R j k (diffP P) v

/-- The quotient at the removable origin is the polynomial derivative.
Only J occurs with i = 0 and J.eval 0 = 0. -/
def N (j k : ℝ) (i : ℕ) (P : ℝ[X]) (v : ℝ) :=
  let Q := diffP^[i] P
  shapeL * (d j k)^i * (1-v) * (if v = 0 then Q.derivative.eval 0 else Q.eval v / v)

/-- The endpoint prescription is the genuine continuous extension
for i > 0, and for i = 0 on a polynomial vanishing at zero. -/
theorem N_continuous (j k : ℝ) (i : ℕ) (P : ℝ[X]) (hz : i = 0 → P.eval 0 = 0) :
    Continuous (N j k i P) := by
  let Q := diffP^[i] P
  have origin : Q.eval 0 = 0 := by
    unfold Q
    cases i with
    | zero => exact hz rfl
    | succ n => simp [Function.iterate_succ_apply',diffP]
  obtain ⟨M,e⟩ := Polynomial.X_dvd_iff.mpr (Q.coeff_zero_eq_eval_zero.trans origin)
  have eq : ∀ v : ℝ, (if v = 0 then Q.derivative.eval 0 else Q.eval v / v) = M.eval v := by
    intro v
    by_cases h : v = 0
    · subst v
      simp [e,Polynomial.derivative_mul]
    rw [ite_eq_right h,e,Polynomial.eval_mul,Polynomial.eval_X,mul_div_cancel_left₀ _ h]
  have f : N j k i P = fun v => shapeL * (d j k)^i * (1-v) * M.eval v := by
    funext v
    exact congrArg (fun z => shapeL * (d j k)^i * (1-v) * z) (eq v)
  rw [f]
  exact (continuous_const.mul (continuous_const.sub continuous_id)).mul M.continuous

def coeff (j k : ℝ) (P : Polys) (v C G : ℝ) :=
  R j k P.S v + C * R j k P.J v + G * R j k P.P₀ v

def stationary (α j k : ℝ) (P : Polys) (v : ℝ) (n : ℝ → ℝ) :=
  let c := shapeC j k
  let p := α-1
  let z := zeta phiZero (β j) n
  let r := avg n z
  let m := avg n (fun t => t^2)
  let u := (avg n id)^2
  let C := interaction ℓ n n
  let G := avg n gauss
  let T := avg n (fun t => t^2 * gauss t)
  let H := avg n (fun t => z t * gauss t)
  let V := coupling ℓ n z
  let U := avg n (fun t => avg n (fun y => ℓ * |t-y| * kernel ℓ t y))
  let B := fun (i : ℕ) (Q : ℝ[X]) => N j k i Q v
  r * (B 1 P.S + B 2 P.S) +
    (1/2) * (1-m/c) * R j k (P.bB+P.bF) v -
    r * B 1 P.bB - d j k * u / (2*c) * R j k (diffP P.bF) v +
    (c*ℓ^2*C - 2*c*ℓ*diag n + U/2) * R j k P.J v + α*p*r*B 0 P.J +
    r*C*(α*p*B 0 P.J - (α+p)*B 1 P.J + B 2 P.J) -
    2*α*V*(p*B 0 P.J - B 1 P.J) +
    (1/2)*((1+c)*T-c*G)*R j k P.P₀ v +
    r*G*(B 2 P.P₀ - p*B 1 P.P₀) + α*H*B 1 P.P₀

def driftForm (α j k τ : ℝ) (P : Polys) (v : ℝ) (n : ℝ → ℝ) :=
  stationary α j k P v n + A j k τ P.S v +
    interaction ℓ n n * A j k τ P.J v + avg n gauss * A j k τ P.P₀ v

def signs (j k : ℝ) (P : Polys) : Prop :=
  ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ R j k P.J v ∧
    0 < min (R j k P.S v) (R j k (P.S+P.P₀) v)

def Shape (α j k : ℝ) (P : Polys) : Prop :=
  signs j k P ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ n : ℝ → ℝ, Dens n →
    (1 - β j) * driftForm α j k (σ k) P v n ≤ -(1/(2:ℝ)^28)

def DriftSign (α j k τ : ℝ) (P : Polys) : Prop :=
  ∀ v ∈ Icc (0:ℝ) 1, ∀ n : ℝ → ℝ, Dens n → driftForm α j k τ P v n ≤ 0

variable {α j k v C G : ℝ} {P : Polys}

theorem drift_shift (P : Polys) (α j k τ ε v : ℝ) (n : ℝ → ℝ) :
    driftForm α j k (τ+ε) P v n =
      driftForm α j k τ P v n + ε * coeff j k P v (interaction ℓ n n) (avg n gauss) := by
  unfold driftForm A coeff
  ring

private theorem average_unit {n f : ℝ → ℝ} (hn : Density n)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) : avg n f ∈ Icc (0:ℝ) 1 := by
  have a : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ n t * f t :=
    hn.nonneg.mono fun t ht => mul_nonneg ht (hf t).1
  refine ⟨integral_nonneg_of_ae a,?_⟩
  refine (integral_mono_of_nonneg (f := fun t => n t * f t) a hn.integrable ?_).trans hn.mass.le
  exact hn.nonneg.mono fun t ht => mul_le_of_le_one_right ht (hf t).2

theorem shape_unit {n : ℝ → ℝ} (hn : Dens n) :
    interaction ℓ n n ∈ Icc (0:ℝ) 1 ∧ avg n gauss ∈ Icc (0:ℝ) 1 :=
  ⟨average_unit (f := potential ℓ n) hn.1
      (Theory07.potential_bounds (by norm_num [ℓ]) hn.1),
    average_unit hn.1 fun x => ⟨(Theory07.gauss_bounds x).1.le,(Theory07.gauss_bounds x).2⟩⟩

theorem coeff_lower (h : Regime α j k) (sg : signs j k P) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ C ∈ Icc (0:ℝ) 1, ∀ G ∈ Icc (0:ℝ) 1,
      m ≤ coeff j k P v C G := by
  let f := fun t => min (R j k P.S t) (R j k (P.S+P.P₀) t)
  have cf : ContinuousOn f (Icc 0 1) := (R_cont h P.S).inf (R_cont h (P.S+P.P₀))
  obtain ⟨x,hx,i⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cf
  refine ⟨f x,(sg x hx).2,?_⟩
  intro v hv C hc G hg
  have hl : f x ≤ min (R j k P.S v) (R j k (P.S+P.P₀) v) := i hv
  have lo := hl.trans (min_le_left _ _)
  have hi := hl.trans (min_le_right _ _)
  rw [R_add h _ _ hv] at hi
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hg.2),
    mul_le_mul_of_nonneg_left hi hg.1,mul_nonneg hc.1 (sg v hv).1]

theorem coeff_upper (h : Regime α j k) (P : Polys) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ C ∈ Icc (0:ℝ) 1, ∀ G ∈ Icc (0:ℝ) 1,
      coeff j k P v C G ≤ M := by
  let f := fun t => |R j k P.S t| + |R j k P.J t| + |R j k P.P₀ t|
  have cf : ContinuousOn f (Icc 0 1) :=
    ((R_cont h _).abs.add (R_cont h _).abs).add (R_cont h _).abs
  obtain ⟨x,_,i⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cf
  refine ⟨f x,by unfold f; positivity,?_⟩
  intro v hv C hc G hg
  have mul {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (z : ℝ) : a*z ≤ |z| :=
    (mul_le_mul_of_nonneg_left (le_abs_self z) ha.1).trans
      (mul_le_of_le_one_left (abs_nonneg z) ha.2)
  exact (add_le_add (add_le_add (le_abs_self _) (mul hc _)) (mul hg _)).trans (i hv)

/-- One strict improvement works for every v and every density. Neither
the value of the return exponent nor subcriticality enters here. -/
theorem improve_exponent (h : Regime α j k) (shape : Shape α j k P) :
    ∃ τ : ℝ, σ k < τ ∧ τ < 1 ∧ DriftSign α j k τ P := by
  obtain ⟨M,hM,m⟩ := coeff_upper h P
  have mp : 0 < 1+M := by positivity
  obtain ⟨ε,hp,he⟩ := exists_between (lt_min (sub_pos.mpr h.σlt)
    (show 0 < (1/(2:ℝ)^29)/(1+M) by positivity))
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp he
  refine ⟨σ k+ε,lt_add_of_pos_right _ hp,by linarith,?_⟩
  intro v hv n hn
  obtain ⟨hc,hg⟩ := shape_unit hn
  have b := m v hv _ hc _ hg
  have step : (1-β j) * (ε * coeff j k P v (interaction ℓ n n) (avg n gauss)) ≤
      1/(2:ℝ)^29 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (b.trans (le_add_of_nonneg_left zero_le_one)) hp.le)
      h.bgap.1.le) ?_
    exact (mul_le_of_le_one_left (mul_pos hp mp).le h.bgap.2).trans
      ((lt_div_iff₀ mp).mp e₂).le
  rw [drift_shift]
  apply le_of_mul_le_mul_left _ h.bgap.1
  rw [mul_zero,mul_add]
  linarith only [step,shape.2 v hv n hn]

end Unified.QuantZoom
