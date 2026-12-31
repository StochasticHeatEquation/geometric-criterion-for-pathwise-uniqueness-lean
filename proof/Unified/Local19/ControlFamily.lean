import Unified.Local19.BernsteinTransform
import Unified.Local19.Linked

/-! The real controls in the cert-envelope formula (25b7dffd).
For a fixed box use degree 19 for A, D A and J. The proof works for
any three bounded arrays, independently of how D A was computed. -/

noncomputable section
open Real Finset Polynomial

namespace Unified.Local19

abbrev Control19 := Fin 20 → ℝ

def controlPoly (b : Control19) : ℝ[X] :=
  ∑ i, C (b i) * (C (Nat.choose 19 i.val : ℝ) * X ^ i.val * (1-X) ^ (19-i.val))

theorem controlPoly_degree (b : Control19) : (controlPoly b).natDegree ≤ 19 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_mul_le.trans ?_
  have h : natDegree ((1:ℝ[X])-X) ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h1 := (natDegree_C_mul_le (Nat.choose 19 i.val : ℝ) ((X:ℝ[X])^i.val)).trans
    (natDegree_X_pow_le i.val)
  have h2 := natDegree_pow_le_of_le (19-i.val) h
  exact (Nat.add_le_add h1 h2).trans (by rw [mul_one]; omega)

theorem controlPoly_eval (b : Control19) (v : ℝ) :
    (controlPoly b).eval v = bernsteinValue (N := 19) b v := by
  simp only [controlPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_one, bernsteinValue]

theorem controlPoly_bound {b : Control19} {v M : ℝ} (hb : ∀ i, |b i| ≤ M)
    (hv : v ∈ Set.Icc 0 1) : |(controlPoly b).eval v| ≤ M := by
  have h : shiftedSum (N := 19) b v 0 = bernsteinValue (N := 19) b v := by
    rw [shiftedSum_eq hv]
    simp
  rw [controlPoly_eval, ← h, shiftedSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, M * shiftedBasis 19 v i 0 := by
      refine sum_le_sum fun i _ => ?_
      have hn := shiftedBasis_nonneg hv i 0
      rw [abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (hb i) hn
    _ = M := by rw [← mul_sum, shifted_partition hv]; simp [shiftH]

variable {M : ℝ} {n : ℕ}

def controlRow (a : Fin n → ℝ) (b : Fin n → Control19) : ℝ[X] :=
  ∑ i, C (a i) * controlPoly (b i)

theorem controlRow_degree (a : Fin n → ℝ) (b : Fin n → Control19) :
    (controlRow a b).natDegree ≤ 19 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (controlPoly_degree (b i))

theorem controlRow_eval (a : Fin n → ℝ) (b : Fin n → Control19) (v : ℝ) :
    (controlRow a b).eval v = ∑ i, a i * (controlPoly (b i)).eval v := by
  simp only [controlRow, eval_finsetSum, eval_mul, eval_C]

structure ControlFamily (M : ℝ) where
  B : Fin 9 → Control19
  D : Fin 9 → Control19
  J : Fin 8 → Control19
  boundB : ∀ i j, |B i j| ≤ M
  boundD : ∀ i j, |D i j| ≤ M
  boundJ : ∀ i j, |J i j| ≤ M

structure BoxRow (X Y : Panel) where
  subX : X.interval ⊆ globalX.interval
  subY : Y.interval ⊆ globalBeta.interval
  a : ℝ → ℝ → Fin 9 → ℝ
  d : ℝ → ℝ → Fin 8 → ℝ
  mass : ∀ x ∈ X.interval, ∀ y ∈ Y.interval, ∑ i, |a x y i| ≤ 12
  firstX : ∀ y ∈ Y.interval, MultiplierDiscs X.interval (fun i x => a x y i) 0.28 250
  firstY : ∀ x ∈ X.interval, MultiplierDiscs Y.interval (fun i y => a x y i) 0.8 250
  secondX : ∀ y ∈ Y.interval, MultiplierDiscs X.interval (fun i x => d x y i) 0.28 40
  secondY : ∀ x ∈ X.interval, MultiplierDiscs Y.interval (fun i y => d x y i) 0.8 40

namespace BoxRow

variable {X Y : Panel} (p : BoxRow X Y) (f : ControlFamily M) {v : ℝ}

def raw (x y : ℝ) : ℝ[X] :=
  controlRow (p.a x y) f.B + controlRow (p.d x y) f.J

def value (v x y : ℝ) :=
  (p.raw f x y).eval v + ∑ i, (-p.a x y i) * polyTransform (f.D i) x y v

theorem raw_degree (x y : ℝ) : (p.raw f x y).natDegree ≤ 19 :=
  (natDegree_add_le _ _).trans (max_le (controlRow_degree _ _) (controlRow_degree _ _))

theorem formula (v x y : ℝ) :
    p.value f v x y =
      (∑ i, p.a x y i * ((controlPoly (f.B i)).eval v - polyTransform (f.D i) x y v)) +
      ∑ i, p.d x y i * (controlPoly (f.J i)).eval v := by
  simp only [value, raw, eval_add, controlRow_eval, mul_sub, sum_sub_distrib, neg_mul,
    sum_neg_distrib]
  ring

def axisX (hv : v ∈ Set.Icc 0 1) {y : ℝ} (hy : y ∈ Y.interval) :
    AxisData X.interval 0.28 M (fun x => p.value f v x y) where
  B i := (controlPoly (f.B i)).eval v
  J i := (controlPoly (f.J i)).eval v
  T i x := polyTransform (f.D i) x y v
  a i x := p.a x y i
  d i x := p.d x y i
  boundB i := controlPoly_bound (f.boundB i) hv
  boundJ i := controlPoly_bound (f.boundJ i) hv
  kernel i x hx := by
    obtain ⟨G,hG,hn,hr⟩ := (polyTransform_discs hv _ (f.boundD i)).alongX y
      (p.subY hy) x (p.subX hx)
    exact ⟨G,hG,hn,fun u hu => hr u (p.subX hu)⟩
  first := p.firstX y hy
  second := p.secondX y hy
  formula x _ := p.formula f v x y

def axisY (hv : v ∈ Set.Icc 0 1) {x : ℝ} (hx : x ∈ X.interval) :
    AxisData Y.interval 0.8 M (p.value f v x) where
  B i := (controlPoly (f.B i)).eval v
  J i := (controlPoly (f.J i)).eval v
  T i y := polyTransform (f.D i) x y v
  a i y := p.a x y i
  d i y := p.d x y i
  boundB i := controlPoly_bound (f.boundB i) hv
  boundJ i := controlPoly_bound (f.boundJ i) hv
  kernel i y hy := by
    obtain ⟨G,hG,hn,hr⟩ := (polyTransform_discs hv _ (f.boundD i)).alongY x
      (p.subX hx) y (p.subY hy)
    exact ⟨G,hG,hn,fun u hu => hr u (p.subY hu)⟩
  first := p.firstY x hx
  second := p.secondY x hx
  formula y _ := p.formula f v x y

theorem discs (hv : v ∈ Set.Icc 0 1) :
    ParameterDiscs X Y (p.value f v) (2^14*M) :=
  parameter_discs_of_axes ((abs_nonneg _).trans (f.boundB 0 0))
    (fun _ => p.axisX f hv) (fun _ => p.axisY f hv)

end BoxRow
end Unified.Local19
