import Unified.DotTakeover.NTA.Box

/-!
Each differentiation of a weighted term gives three terms. It can hit
the heat weight, the cutoff, or the approximation. This representation
handles the two mixed derivatives by exactly the same estimates.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Unified.NTA
open Theory09

variable {F P W C : Field2} {K R e c s : ℝ}

def PControl (K R e : ℝ) (P F : Field2) : Prop :=
  Near (2*R) e P F ∧ ∀ p, |F p| ≤ K

private def Pair (S : (ℝ → ℝ) → ℝ → Prop) (W : Field2) (s : ℝ) : Prop :=
  ∃ u v a b, S u a ∧ S v b ∧ W = ten u v ∧ s = a*b

private structure PairJet (S : (ℝ → ℝ) → ℝ → Prop) (W : Field2) : Prop where
  smooth : ContDiff ℝ ∞ W
  val : Pair S W 1
  first : ∀ i, Pair S (D i W) 0
  second : ∀ i j, Pair S (D i (D j W)) 0

private theorem pair_jet {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (S : (ℝ → ℝ) → ℝ → Prop)
    (h₀ : S u 1) (h₁ : S (deriv u) 0) (h₂ : S (deriv (deriv u)) 0) :
    PairJet S (ten u u) := by
  have hd := (contDiff_infty_iff_deriv.mp hu).2
  have mk {f g : ℝ → ℝ} {a b : ℝ} (hf : S f a) (hg : S g b) :
      Pair S (ten f g) (a*b) := ⟨f,g,a,b,hf,hg,rfl,rfl⟩
  refine ⟨smooth_ten hu hu, by simpa only [one_mul] using mk h₀ h₀, ?_, ?_⟩
  · intro i
    cases i
    · rw [D_ten_x hu hu]
      simpa only [zero_mul] using mk h₁ h₀
    · rw [D_ten_y hu hu]
      simpa only [one_mul] using mk h₀ h₁
  · intro i j
    cases i <;> cases j
    · rw [D_ten_x hu hu, D_ten_x hd hu]
      simpa only [zero_mul] using mk h₂ h₀
    · rw [D_ten_y hu hu, D_ten_x hu hd]
      simpa only [zero_mul] using mk h₁ h₁
    · rw [D_ten_x hu hu, D_ten_y hd hu]
      simpa only [zero_mul] using mk h₁ h₁
    · rw [D_ten_y hu hu, D_ten_y hu hd]
      simpa only [one_mul] using mk h₀ h₂

private def wCtl (K R e : ℝ) (u : ℝ → ℝ) (_ : ℝ) := WeightControl u K R e
private def cCtl (K R : ℝ) (u : ℝ → ℝ) (a : ℝ) := Window u a R K

def err (K e : ℝ) :=
  K^2 * (K^2 * (e * (1+K))) + e*K * (K^2*(K+1) + K^2*K)

private def term (e : ℝ) (W C : Field2) (c : ℝ) (P F : Field2) (p : Plane) :=
  W p * (C p * P p / (1+e) - c * F p)

private theorem smooth_term (e c : ℝ) (hw : ContDiff ℝ ∞ W) (hc : ContDiff ℝ ∞ C)
    (hp : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (term e W C c P F) :=
  hw.mul (((hc.mul hp).div_const (1+e)).sub ((contDiff_const (c := c)).mul hf))

private theorem D_term (i : Bool) (e c : ℝ)
    (hw : ContDiff ℝ ∞ W) (hc : ContDiff ℝ ∞ C)
    (hp : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ F) :
    D i (term e W C c P F) = fun p =>
      term e (D i W) C c P F p + term e W (D i C) 0 P F p +
      term e W C c (D i P) (D i F) p := by
  have h₁ := (hc.mul hp).div_const (1+e)
  have h₂ := (contDiff_const (c := c)).mul hf
  unfold term
  rw [D_mul i hw (h₁.sub h₂), D_sub i h₁ h₂, D_div i (hc.mul hp) (1+e),
    D_mul i hc hp, D_const_mul i hf c]
  funext p
  ring

/-- Reduce the one-point estimate to the repository's scalar inequality.
The two scalar functions here are constant at the chosen *point*. Outside
the square we may replace the approximant value by the target value since
the cutoff product vanishes there. -/
private theorem term_bound (hR : 1 ≤ R) (hK : 1 ≤ K) (he : e ∈ Ioc (0:ℝ) 1)
    (hw : Pair (wCtl K R e) W s) (hc : Pair (cCtl K R) C c)
    (h : PControl K R e P F) (p : Plane) :
    |term e W C c P F p| ≤ err K e := by
  classical
  obtain ⟨u,v,_,_,hu,hv,rfl,_⟩ := hw
  obtain ⟨χ,ψ,a,b,hχ,hψ,rfl,rfl⟩ := hc
  change WeightControl u K R e at hu
  change WeightControl v K R e at hv
  change Window χ a R K at hχ
  change Window ψ b R K at hψ
  let z := if p ∈ box (2*R) then P p else F p
  have hz : |z - F p| ≤ e := by
    by_cases hh : p ∈ box (2*R)
    · simpa only [z, ite_eq_left hh] using h.1 p hh
    · simpa only [z, ite_eq_right hh, sub_self, abs_zero] using he.1.le
  have eq : ten χ ψ p * P p = ten χ ψ p * z := by
    by_cases hh : p ∈ box (2*R)
    · simp only [z, ite_eq_left hh]
    have hzero : ten χ ψ p = 0 := by
      by_cases hx : |p.1| ≤ 2*R
      · have hy : 2*R < |p.2| := lt_of_not_ge fun hy =>
          hh ⟨abs_le.mp hx, abs_le.mp hy⟩
        simp only [ten, hψ.outer _ hy, mul_zero]
      · simp only [ten, hχ.outer _ (lt_of_not_ge hx), zero_mul]
    rw [hzero,zero_mul,zero_mul]
  unfold term
  rw [eq]
  exact weighted_error (U := u) (V := v) (f := fun _ => F p) (P := fun _ => z)
    (zero_lt_one.trans_le hR) hK he.1 he.2 he.1.le hχ hψ hu.bound hv.bound
    hu.tail hv.tail (fun _ => h.2 p) (fun _ _ => hz) p.1 p.2

private theorem three {x y z E : ℝ} (hx : |x| ≤ E) (hy : |y| ≤ E) (hz : |z| ≤ E) :
    |x+y+z| ≤ 3*E := by
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hy))
    hz).trans_eq (by ring))

private theorem first_bound (hR : 1 ≤ R) (hK : 1 ≤ K) (he : e ∈ Ioc (0:ℝ) 1)
    (i : Bool) (hw : ContDiff ℝ ∞ W) (hc : ContDiff ℝ ∞ C)
    (hp : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ F)
    (hW : Pair (wCtl K R e) W s) (hC : Pair (cCtl K R) C c)
    (hP : PControl K R e P F)
    (hw' : Pair (wCtl K R e) (D i W) 0) (hc' : Pair (cCtl K R) (D i C) 0)
    (hp' : PControl K R e (D i P) (D i F)) (p : Plane) :
    |D i (term e W C c P F) p| ≤ 3 * err K e := by
  rw [D_term i e c hw hc hp hf]
  exact three (term_bound hR hK he hw' hC hP p) (term_bound hR hK he hW hc' hP p)
    (term_bound hR hK he hW hC hp' p)

private theorem second_bound (hR : 1 ≤ R) (hK : 1 ≤ K) (he : e ∈ Ioc (0:ℝ) 1)
    (hw : PairJet (wCtl K R e) W) (hc : PairJet (cCtl K R) C)
    (hp : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ F)
    (h : Jet (PControl K R e) P F) (i j : Bool) (p : Plane) :
    |D i (D j (term e W C 1 P F)) p| ≤ 3 * (3 * err K e) := by
  have hW := hw.smooth
  have hC := hc.smooth
  have h₁ := smooth_term e 1 (smooth_D j hW) hC hp hf
  have h₂ := smooth_term e 0 hW (smooth_D j hC) hp hf
  have h₃ := smooth_term e 1 hW hC (smooth_D j hp) (smooth_D j hf)
  rw [D_term j e 1 hW hC hp hf, D_add i (h₁.add h₂) h₃, D_add i h₁ h₂]
  exact three
    (first_bound hR hK he i (smooth_D j hW) hC hp hf (hw.first j) hc.val h.val
      (hw.second i j) (hc.first i) (h.first i) p)
    (first_bound hR hK he i hW (smooth_D j hC) hp hf hw.val (hc.first j) h.val
      (hw.first i) (hc.second i j) (h.first i) p)
    (first_bound hR hK he i hW hC (smooth_D j hp) (smooth_D j hf)
      hw.val hc.val (h.first j) (hw.first i) (hc.first i) (h.second i j) p)

def weightedError (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (F : Field2) (p : Plane) :=
  w p.1 * w p.2 * (G p.1 p.2 - F p)

structure C2Error (d : ℝ) (H : Field2) : Prop where
  val : ∀ p, |H p| ≤ d
  first : ∀ i p, |D i H p| ≤ d
  second : ∀ i j p, |D i (D j H) p| ≤ d

def trim (R e : ℝ) (P : Field2) (x y : ℝ) :=
  cut R x * cut R y * P (x,y) / (1+e)

theorem trim_sum (hR : 1 ≤ R) (hp : Split P) (e : ℝ) : SmoothSum (trim R e P) := by
  obtain ⟨hc,hk,_⟩ := cut_data hR
  unfold trim
  induction hp with
  | pure u v hu hv =>
    let f := fun x => cut R x * (u x * (1+e)⁻¹)
    let g := fun y => cut R y * v y
    have hf : ContDiff ℝ ∞ f := hc.mul (hu.mul contDiff_const)
    have hg : ContDiff ℝ ∞ g := hc.mul hv
    have kf : HasCompactSupport f := hk.mul_right (f' := fun x => u x * (1+e)⁻¹)
    have kg : HasCompactSupport g := hk.mul_right (f' := v)
    convert SmoothSum.pure f g hf hg kf kg using 1
    funext x y
    unfold f g ten
    ring
  | add _ _ ih ik =>
    simp only [mul_add,add_div]
    exact .add ih ik

theorem trim_unit (hR : 1 ≤ R) (he : 0 < e) (hu : ∀ p, |F p| ≤ 1)
    (hp : Near (2*R) e P F) (x y : ℝ) : |trim R e P x y| ≤ 1 := by
  have h := (cut_data hR).2.2
  by_cases hx : |x| ≤ 2*R
  · by_cases hy : |y| ≤ 2*R
    · have hs := hp (x,y) ⟨abs_le.mp hx,abs_le.mp hy⟩
      have hP : |P (x,y)| ≤ 1+e := by
        linarith [abs_sub_abs_le_abs_sub (P (x,y)) (F (x,y)), hu (x,y)]
      rw [trim, abs_div, abs_of_pos (by positivity : 0 < 1+e),
        div_le_iff₀ (by positivity), abs_mul, abs_mul]
      have hxy := mul_le_mul (h.bound x) (h.bound y) (abs_nonneg _) zero_le_one
      simpa only [one_mul] using
        mul_le_mul hxy hP (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)
    · simp [trim, h.outer _ (lt_of_not_ge hy)]
  · simp [trim, h.outer _ (lt_of_not_ge hx)]

/-- One approximation and one global bound for all physical derivatives. -/
theorem weighted_window {w : ℝ → ℝ} (hR : 1 ≤ R) (hK : 1 ≤ K)
    (he : e ∈ Ioc (0:ℝ) 1) (hw : ContDiff ℝ ∞ w)
    (hw₀ : WeightControl w K R e) (hw₁ : WeightControl (deriv w) K R e)
    (hw₂ : WeightControl (deriv (deriv w)) K R e)
    (hc₀ : Window (cut R) 1 R K) (hc₁ : Window (deriv (cut R)) 0 R K)
    (hc₂ : Window (deriv (deriv (cut R))) 0 R K)
    (hf : ContDiff ℝ ∞ F) (hu : ∀ p, |F p| ≤ 1)
    (h₁ : ∀ i p, |D i F p| ≤ K) (h₂ : ∀ i j p, |D i (D j F) p| ≤ K) :
    ∃ G : ℝ → ℝ → ℝ, SmoothSum G ∧ (∀ x y, |G x y| ≤ 1) ∧
      C2Error (9*err K e) (weightedError w G F) := by
  obtain ⟨P,hp,ha⟩ := box_approximation hf (R := 2*R) (by linarith) he.1
  have wj := pair_jet hw (wCtl K R e) hw₀ hw₁ hw₂
  have cj := pair_jet (cut_data hR).1 (cCtl K R) hc₀ hc₁ hc₂
  have hj : Jet (PControl K R e) P F :=
    ⟨⟨ha.val, fun p => (hu p).trans hK⟩, fun i => ⟨ha.first i,h₁ i⟩,
      fun i j => ⟨ha.second i j,h₂ i j⟩⟩
  have heq : weightedError w (trim R e P) F =
      term e (ten w w) (ten (cut R) (cut R)) 1 P F := by
    funext p
    simp only [weightedError, trim, term, ten, one_mul]
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hε := he.1
  have hn : 0 ≤ err K e := by unfold err; positivity
  refine ⟨trim R e P, trim_sum hR hp e, trim_unit hR he.1 hu ha.val, ?_⟩
  rw [heq]
  refine ⟨fun p => ?_, fun i p => ?_, fun i j p => ?_⟩
  · exact (term_bound hR hK he wj.val cj.val hj.val p).trans (by linarith)
  · exact (first_bound hR hK he i wj.smooth cj.smooth hp.smooth hf wj.val cj.val
      hj.val (wj.first i) (cj.first i) (hj.first i) p).trans (by linarith)
  · exact (second_bound hR hK he wj cj hp.smooth hf hj i j p).trans_eq (by ring)

end Unified.NTA
