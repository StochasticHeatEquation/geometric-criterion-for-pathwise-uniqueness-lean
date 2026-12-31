import Unified.DotTakeover.ShapePhysical
import Unified.DotTakeover.ShapeTransform

open MeasureTheory Set Filter Polynomial
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

/-- Shift the base of the exact atom curve; this is a polynomial identity
valid also for a signed increment used only to take local derivatives. -/
theorem curve_shift (B : ℝ → ℝ) (z L Q g S k r t : ℝ) :
    atomCurve B z L Q g S k (r+t) =
      atomCurve B (z+r) (L+r*g) (Q+r*S+r^2*k) g (S+2*r*k) k t := by
  have h₁ : z+(r+t)=z+r+t := by ring
  have h₂ : L+(r+t)*g=L+r*g+t*g := by ring
  have h₃ : Q+(r+t)*S+(r+t)^2*k=Q+r*S+r^2*k+t*(S+2*r*k)+t^2*k := by ring
  simp [atomCurve,h₁,h₂,h₃]

def curveFirst (B : ℝ → ℝ) (z L Q g S k r : ℝ) : Fin 4 → ℝ :=
  let Z := z+r
  let Lr := L+r*g
  let Qr := Q+r*S+r^2*k
  let Sr := S+2*r*k
  ![B Z+Z*deriv B Z,deriv B Z*Lr+B Z*g,
    (deriv B Z*Qr+B Z*Sr)/Z-B Z*Qr/Z^2,B Z]

def curveSecond (B : ℝ → ℝ) (z L Q g S k r : ℝ) : Fin 4 → ℝ :=
  let Z := z+r
  let Lr := L+r*g
  let Qr := Q+r*S+r^2*k
  let Sr := S+2*r*k
  let D := deriv B Z
  let DD := deriv (deriv B) Z
  ![2*D+Z*DD,DD*Lr+2*D*g,
    (DD/Z-2*D/Z^2+2*B Z/Z^3)*Qr + 2*(D/Z-B Z/Z^2)*Sr+2*(B Z/Z)*k,D]

theorem Bsharp_curve_first {x β : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (P : ℝ[X]) {z r L Q g S k : ℝ}
    (hz : 0 < z+r) (i : Fin 4) :
    HasDerivAt (fun t => atomCurve (Bsharp x β P) z L Q g S k t i)
      (curveFirst (Bsharp x β P) z L Q g S k r i) r := by
  let B := Bsharp x β P
  obtain ⟨hc,hm,hi,_⟩ := Bsharp_regular hx hβ P
  have hB : HasDerivAt B (deriv B (z+r)) (z+r) :=
    ((hc.differentiableOn (by norm_num)) _ hz).differentiableAt (Ioi_mem_nhds hz) |>.hasDerivAt
  obtain ⟨h₀,h₁,h₂⟩ := curve_first (B := B) (B' := deriv B)
    (L := L) (Q := Q) (g := g) (S := S) (k := k) hz.ne' hB
  have h₃ := curve_primitive_first (B := B) (L := L) (Q := Q) (g := g) (S := S) (k := k)
    (hi _ hz) hm.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem Bsharp_curve_second {x β : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (P : ℝ[X]) {z r L Q g S k : ℝ}
    (hz : 0 < z+r) (i : Fin 4) :
    HasDerivAt (deriv (fun t => atomCurve (Bsharp x β P) z L Q g S k t i))
      (curveSecond (Bsharp x β P) z L Q g S k r i) r := by
  let B := Bsharp x β P
  obtain ⟨hc,hm,hi,_⟩ := Bsharp_regular hx hβ P
  have hB (v : ℝ) (hv : 0 < v) : HasDerivAt B (deriv B v) v :=
    ((hc.differentiableOn (by norm_num)) _ hv).differentiableAt (Ioi_mem_nhds hv) |>.hasDerivAt
  have hd : ContDiffOn ℝ 1 (deriv B) (Ioi 0) := by
    have h := hc
    rw [show (2 : WithTop ℕ∞) = 1+1 from by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at h
    exact h.2.2
  have hB' : HasDerivAt (deriv B) (deriv (deriv B) (z+r)) (z+r) :=
    ((hd.differentiableOn (by norm_num)) _ hz).differentiableAt (Ioi_mem_nhds hz) |>.hasDerivAt
  have H := curve_second (B := B) (B' := deriv B) (B'' := deriv (deriv B))
    (z := z+r) (L := L+r*g) (Q := Q+r*S+r^2*k) (g := g) (S := S+2*r*k) (k := k)
    hz hB hB' hi (fun _ _ => hm.stronglyMeasurable.stronglyMeasurableAtFilter)
  have h (i : Fin 4) : HasDerivAt (deriv (fun t =>
      atomCurve B (z+r) (L+r*g) (Q+r*S+r^2*k) g (S+2*r*k) k t i))
      (curveSecond B z L Q g S k r i) 0 := by
    fin_cases i
    · exact H.1
    · exact H.2.1
    · exact H.2.2.1
    · exact H.2.2.2
  have hZ : HasDerivAt (fun t : ℝ => t-r) 1 r := by simpa using (hasDerivAt_id r).sub_const r
  have h' : HasDerivAt (fun t => deriv (fun v => atomCurve B (z+r) (L+r*g)
      (Q+r*S+r^2*k) g (S+2*r*k) k v i) (t-r)) (curveSecond B z L Q g S k r i) r := by
    have h₁ : HasDerivAt (deriv (fun t => atomCurve B (z+r) (L+r*g) (Q+r*S+r^2*k) g (S+2*r*k) k t i))
        (curveSecond B z L Q g S k r i) (r-r) := by simpa using h i
    simpa [Function.comp_def] using h₁.comp (h := fun t => t-r) r hZ
  apply h'.congr_of_eventuallyEq
  have ho : IsOpen {t : ℝ | 0 < z+t} := (show IsOpen (Ioi (0:ℝ)) from isOpen_Ioi).preimage
    (show Continuous (fun t : ℝ => z+t) from continuous_const.add continuous_id)
  filter_upwards [ho.mem_nhds hz] with t ht
  have ha := Bsharp_curve_first hx hβ P (z := z+r) (r := t-r)
    (L := L+r*g) (Q := Q+r*S+r^2*k) (g := g) (S := S+2*r*k) (k := k)
    (by linarith) i
  have ht' := ((hasDerivAt_id t).sub_const r)
  have hc' := ha.comp t ht'
  have he : (fun v : ℝ => atomCurve B (z+r) (L+r*g) (Q+r*S+r^2*k) g (S+2*r*k) k (v-r) i)
      = fun v => atomCurve B z L Q g S k v i := by
    funext v
    have he := congrArg (fun a : Fin 4 → ℝ => a i) (curve_shift B z L Q g S k r (v-r))
    simpa using he.symm
  rw [← he]
  simpa [B,Function.comp_def,ha.deriv] using hc'.deriv



private theorem shiftedBounds {z L Q g S k r : ℝ} (_hz : 0 < z) (hr : 0 ≤ r)
    (hL : abs L ≤ z) (hQ : abs Q ≤ z^2) (hg : abs g ≤ 1)
    (hS : abs S ≤ 2*z) (hk : abs k ≤ 1) :
    abs (L+r*g) ≤ z+r ∧ abs (Q+r*S+r^2*k) ≤ (z+r)^2 ∧ abs (S+2*r*k) ≤ 2*(z+r) := by
  have hrS : abs (r*S) ≤ r*(2*z) := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hS hr
  have hrk : abs (r^2*k) ≤ r^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_of_le_one_right (sq_nonneg r) hk
  have hrg : abs (r*g) ≤ r := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hg
  have h2rk : abs (2*r*k) ≤ 2*r := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r)]
    exact mul_le_of_le_one_right (by positivity) hk
  refine ⟨(abs_add_le L (r*g)).trans (add_le_add hL hrg),?_,
    (abs_add_le S (2*r*k)).trans (by linarith)⟩
  calc
    abs (Q+r*S+r^2*k) ≤ abs (Q+r*S)+abs (r^2*k) := abs_add_le (Q+r*S) (r^2*k)
    _ ≤ (abs Q+abs (r*S))+abs (r^2*k) := add_le_add (abs_add_le Q (r*S)) le_rfl
    _ ≤ z^2+r*(2*z)+r^2 := add_le_add (add_le_add hQ hrS) hrk
    _ = (z+r)^2 := by ring

private theorem unit_mul {a b M : ℝ} (_hM : 0 ≤ M) (ha : abs a ≤ M) (hb : abs b ≤ 1) :
    abs (a*b) ≤ M := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

private theorem two_mul_bound {a b M : ℝ} (hM : 0 ≤ M) (ha : abs a ≤ M) (hb : abs b ≤ 2) :
    abs (a*b) ≤ 2*M := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) hM).trans_eq (by ring)

private theorem normalizedBounds {b d e l q s g k M : ℝ} (hM : 0 ≤ M)
    (hb : abs b ≤ M) (hd : abs d ≤ M) (he : abs e ≤ M)
    (hl : abs l ≤ 1) (hq : abs q ≤ 1) (hs : abs s ≤ 2)
    (hg : abs g ≤ 1) (hk : abs k ≤ 1) :
    abs (b+d) ≤ 4*M ∧ abs (d*l+b*g) ≤ 4*M ∧
    abs (d*q+b*s-b*q) ≤ 4*M ∧ abs b ≤ 4*M ∧
    abs (2*d+e) ≤ 15*M ∧ abs (e*l+2*d*g) ≤ 15*M ∧
    abs ((e-2*d+2*b)*q+2*(d-b)*s+2*b*k) ≤ 15*M ∧ abs d ≤ 15*M := by
  have hdl := unit_mul hM hd hl
  have hbg := unit_mul hM hb hg
  have hdq := unit_mul hM hd hq
  have hbs := two_mul_bound hM hb hs
  have hbq := unit_mul hM hb hq
  have hel := unit_mul hM he hl
  have h2d : abs (2*d) ≤ 2*M := by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; linarith
  have h2b : abs (2*b) ≤ 2*M := by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; linarith
  have h2dg := unit_mul (by positivity : 0 ≤ 2*M) h2d hg
  have h2bk := unit_mul (by positivity : 0 ≤ 2*M) h2b hk
  have hdmb : abs (d-b) ≤ 2*M := (abs_sub d b).trans (by linarith)
  have hdmb2 : abs (2*(d-b)) ≤ 4*M := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith
  have hterm1 : abs (e-2*d+2*b) ≤ 5*M := by
    calc
      abs (e-2*d+2*b) ≤ abs (e-2*d)+abs (2*b) := abs_add_le _ _
      _ ≤ abs e + abs (2*d) + abs (2*b) := add_le_add (abs_sub e (2*d)) le_rfl
      _ ≤ 5*M := by linarith
  have hterm1q := unit_mul (by positivity : 0 ≤ 5*M) hterm1 hq
  have hterm2s := two_mul_bound (by positivity : 0 ≤ 4*M) hdmb2 hs
  refine ⟨(abs_add_le b d).trans (by linarith),(abs_add_le (d*l) (b*g)).trans (by linarith),
    ?_,hb.trans (by linarith),(abs_add_le (2*d) e).trans (by linarith),
    (abs_add_le (e*l) (2*d*g)).trans (by linarith),?_,hd.trans (by linarith)⟩
  · calc
      abs (d*q+b*s-b*q) ≤ abs (d*q+b*s)+abs (b*q) := abs_sub _ _
      _ ≤ abs (d*q)+abs (b*s)+abs (b*q) := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 4*M := by linarith
  · calc
      abs ((e-2*d+2*b)*q+2*(d-b)*s+2*b*k) ≤
        abs ((e-2*d+2*b)*q+2*(d-b)*s)+abs (2*b*k) := abs_add_le _ _
      _ ≤ abs ((e-2*d+2*b)*q)+abs (2*(d-b)*s)+abs (2*b*k) :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 15*M := by linarith

theorem curve_jet_bounds (B : ℝ → ℝ) {M z L Q g S k r : ℝ}
    (hM : 0 ≤ M) (hz : 0 < z) (hr : 0 ≤ r)
    (hL : abs L ≤ z) (hQ : abs Q ≤ z^2) (hg : abs g ≤ 1)
    (hS : abs S ≤ 2*z) (hk : abs k ≤ 1)
    (hB : abs (B (z+r)) ≤ M) (hD : abs ((z+r)*deriv B (z+r)) ≤ M)
    (hDD : abs ((z+r)^2*deriv (deriv B) (z+r)) ≤ M) (i : Fin 4) :
    abs (curveFirst B z L Q g S k r i) ≤ 4*M ∧
    abs (curveSecond B z L Q g S k r i) ≤ 15*M/(z+r) := by
  let Z := z+r
  let l := (L+r*g)/Z
  let q := (Q+r*S+r^2*k)/Z^2
  let s := (S+2*r*k)/Z
  let b := B Z
  let d := Z*deriv B Z
  let e := Z^2*deriv (deriv B) Z
  have hp : 0 < Z := add_pos_of_pos_of_nonneg hz hr
  obtain ⟨hl,hq,hs⟩ := shiftedBounds hz hr hL hQ hg hS hk
  have hl' : abs l ≤ 1 := by
    unfold l
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr hl
  have hq' : abs q ≤ 1 := by
    unfold q
    have hp2 : 0 < Z^2 := by positivity
    rw [abs_div,abs_of_pos hp2]
    exact (div_le_one hp2).mpr hq
  have hs' : abs s ≤ 2 := by
    unfold s
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).2 hs
  have hb : abs b ≤ M := hB
  have hd : abs d ≤ M := hD
  have he : abs e ≤ M := hDD
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := normalizedBounds hM hb hd he hl' hq' hs' hg hk
  suffices H : abs (curveFirst B z L Q g S k r i) ≤ 4*M ∧
      abs (Z * curveSecond B z L Q g S k r i) ≤ 15*M by
    refine ⟨H.1,(le_div_iff₀ hp).2 ?_⟩
    rw [mul_comm,← abs_of_pos hp,← abs_mul]
    exact H.2
  fin_cases i
  · change abs (b+d) ≤ 4*M ∧ abs (Z*(2*deriv B Z+Z*deriv (deriv B) Z)) ≤ 15*M
    have heq : Z*(2*deriv B Z+Z*deriv (deriv B) Z)=2*d+e := by unfold d e; ring
    rw [heq]
    exact ⟨h₀,h₄⟩
  · have hA : curveFirst B z L Q g S k r 1 = d*l+b*g := by
      change deriv B Z*(L+r*g)+b*g = _
      unfold d l
      field_simp
    have hC : Z*curveSecond B z L Q g S k r 1 = e*l+2*d*g := by
      change Z*(deriv (deriv B) Z*(L+r*g)+2*deriv B Z*g) = _
      unfold e l d
      field_simp
    change abs (curveFirst B z L Q g S k r 1) ≤ 4*M ∧ abs (Z*curveSecond B z L Q g S k r 1) ≤ 15*M
    rw [hA,hC]
    exact ⟨h₁,h₅⟩
  · have hA : curveFirst B z L Q g S k r 2 = d*q+b*s-b*q := by
      change (deriv B Z*(Q+r*S+r^2*k)+b*(S+2*r*k))/Z-b*(Q+r*S+r^2*k)/Z^2 = _
      unfold d q s
      field_simp
    have hC : Z*curveSecond B z L Q g S k r 2 = (e-2*d+2*b)*q+2*(d-b)*s+2*b*k := by
      change Z*((deriv (deriv B) Z/Z-2*deriv B Z/Z^2+2*b/Z^3)*(Q+r*S+r^2*k)+
        2*(deriv B Z/Z-b/Z^2)*(S+2*r*k)+2*(b/Z)*k) = _
      unfold e d q s
      field_simp
    change abs (curveFirst B z L Q g S k r 2) ≤ 4*M ∧ abs (Z*curveSecond B z L Q g S k r 2) ≤ 15*M
    rw [hA,hC]
    exact ⟨h₂,h₆⟩
  · exact ⟨h₃,h₇⟩


/-- Original smooth factor: linear raw increment and compensated error
bounded both linearly and quadratically for every nonnegative atom size. -/
theorem Bsharp_curve_remainder {x β : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (P : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {z L Q g S k r : ℝ}, 0 < z → 0 ≤ r →
      |L| ≤ z → |Q| ≤ z^2 → |g| ≤ 1 → |S| ≤ 2*z → |k| ≤ 1 →
      ∀ i : Fin 4,
      let f := fun t => atomCurve (Bsharp x β P) z L Q g S k t i
      |f r-f 0| ≤ 4*M*r ∧
      |f r-f 0-r*deriv f 0| ≤ min (8*M*r) (15*M/z*r^2) := by
  obtain ⟨_,_,_,M,hM,hB⟩ := Bsharp_regular hx hβ P
  refine ⟨M,hM,?_⟩
  intro z L Q g S k r hz hr hL hQ hg hS hk i f
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < z+t := add_pos_of_pos_of_nonneg hz ht
  have hf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (curveFirst (Bsharp x β P) z L Q g S k t i) t :=
    Bsharp_curve_first hx hβ P (hpos t ht) i
  have hh (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (deriv f) (curveSecond (Bsharp x β P) z L Q g S k t i) t :=
    Bsharp_curve_second hx hβ P (hpos t ht) i
  have hjet (t : ℝ) (ht : 0 ≤ t) :=
    curve_jet_bounds (Bsharp x β P) hM hz ht hL hQ hg hS hk
      (hB _ (hpos t ht)).1 (hB _ (hpos t ht)).2.1 (hB _ (hpos t ht)).2.2 i
  have hraw : |f r-f 0| ≤ 4*M*r := by
    have he := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun t => curveFirst (Bsharp x β P) z L Q g S k t i) (C := 4*M)
      (fun t (ht : t ∈ Icc 0 r) => (hf t ht.1).hasDerivWithinAt)
      (fun t (ht : t ∈ Icc 0 r) => by rw [Real.norm_eq_abs]; exact (hjet t ht.1).1)
      (show 0 ∈ Icc 0 r from ⟨le_rfl,hr⟩) (show r ∈ Icc 0 r from ⟨hr,le_rfl⟩)
    simpa [Real.norm_eq_abs,abs_of_nonneg hr] using he
  have hlin : |deriv f 0| ≤ 4*M := by rw [(hf 0 le_rfl).deriv]; exact (hjet 0 le_rfl).1
  have hdiff (t : ℝ) (ht : 0 ≤ t) : |deriv f t-deriv f 0| ≤ 15*M/z*t := by
    have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv f) (f' := fun v => curveSecond (Bsharp x β P) z L Q g S k v i) (C := 15*M/z)
      (fun v (hv : v ∈ Icc 0 t) => (hh v hv.1).hasDerivWithinAt)
      (fun v (hv : v ∈ Icc 0 t) => by
        rw [Real.norm_eq_abs]
        exact (hjet v hv.1).2.trans (div_le_div_of_nonneg_left (by positivity) hz
          (le_add_of_nonneg_right hv.1)))
      (show 0 ∈ Icc 0 t from ⟨le_rfl,ht⟩) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
    simpa [Real.norm_eq_abs,abs_of_nonneg ht] using he
  refine ⟨hraw,le_min ?_ ?_⟩
  · calc
      |f r-f 0-r*deriv f 0| ≤ |f r-f 0| + |r*deriv f 0| := abs_sub _ _
      _ ≤ 4*M*r+r*(4*M) := by rw [abs_mul,abs_of_nonneg hr]; gcongr
      _ = 8*M*r := by ring
  · have hd (t : ℝ) (ht : t ∈ Icc 0 r) :
        HasDerivAt (fun v => f v-f 0-v*deriv f 0) (deriv f t-deriv f 0) t := by
      convert ((hf t ht.1).sub_const (f 0)).sub ((hasDerivAt_id t).mul_const (deriv f 0)) using 1
      · ext v; rfl
      · rw [(hf t ht.1).deriv]; simp
    have he := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f t-f 0-t*deriv f 0) (f' := fun t => deriv f t-deriv f 0) (C := 15*M/z*r)
      (fun t (ht : t ∈ Icc 0 r) => (hd t ht).hasDerivWithinAt)
      (fun t (ht : t ∈ Icc 0 r) => by
        rw [Real.norm_eq_abs]
        exact (hdiff t ht.1).trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
      (show 0 ∈ Icc 0 r from ⟨le_rfl,hr⟩) (show r ∈ Icc 0 r from ⟨hr,le_rfl⟩)
    have he' : |f r-f 0-r*deriv f 0| ≤ 15*M/z*r*r := by
      simpa [Real.norm_eq_abs,abs_of_nonneg hr] using he
    convert he' using 1; ring


theorem lin_unit_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : ∀ t, ‖f t‖ ≤ 1) : abs (lin μ f) ≤ mass μ := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := f) (g := fun _ => (1:ℝ))
    (integrable_const _) (Eventually.of_forall hf)
  simpa [lin,mass,Real.norm_eq_abs] using h

theorem quad_unit_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {K : ℝ → ℝ → ℝ}
    (hK : ∀ s t, ‖K s t‖ ≤ 1) : abs (quad μ K) ≤ mass μ^2 := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun s => ∫ t, K s t ∂μ)
    (g := fun _ => mass μ) (integrable_const _)
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]
      exact lin_unit_bound μ (hK s))
  simpa [quad,mass,Real.norm_eq_abs,pow_two] using h

/-- The right derivative refers to the actual nonnegative physical atom, not
the signed scalar extension. It contains the original heat weight factor. -/
theorem physical_right_deriv {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X])
    (c h k x y : ℝ) (hh : 0 < h) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hz : 0 < mass (weightedLaw c h k x μ)) (i : Fin 4) {b : ℝ} (hb : 0 ≤ b) :
    let ν := weightedLaw c h k x μ
    let ty := shapeCoordinate c h x y
    let f := fun t => atomCurve (Bsharp x₀ β P) (mass ν) (lin ν originalG) (quad ν originalK)
      (originalG ty) (lin ν (fun t => originalK t ty)+lin ν (originalK ty)) 1 t i
    HasDerivWithinAt (fun t => shapeTests (Bsharp x₀ β P) originalG originalK
      (weightedLaw c h k x (μ+atom t y)) i)
      (deriv f (Unified.Theory09.weight h k x y*b) * Unified.Theory09.weight h k x y) (Ici 0) b := by
  intro ν ty f
  let w := Unified.Theory09.weight h k x y
  have hw : 0 ≤ w := Unified.Theory09.weight_nonneg hh k x y
  have hF : DifferentiableAt ℝ f (w*b) :=
    (Bsharp_curve_first hx hβ P (z := mass ν) (r := w*b) (L := lin ν originalG) (Q := quad ν originalK)
      (g := originalG ty) (S := lin ν (fun t => originalK t ty)+lin ν (originalK ty)) (k := 1)
      (add_pos_of_pos_of_nonneg hz (mul_nonneg hw hb)) i).differentiableAt
  have hW : HasDerivAt (fun t => w*t) w b := by simpa using (hasDerivAt_id b).const_mul w
  have hComp := hF.hasDerivAt.comp b hW
  have h' : HasDerivWithinAt (fun t => f (w*t)) (deriv f (w*b)*w) (Ici 0) b := hComp.hasDerivWithinAt
  refine h'.congr (fun t ht => ?_) ?_
  · exact congrArg (fun a : Fin 4 → ℝ => a i)
      (original_atomCurve c h k x y hh ht μ (Bsharp x₀ β P) hz)
  · exact congrArg (fun a : Fin 4 → ℝ => a i)
      (original_atomCurve c h k x y hh hb μ (Bsharp x₀ β P) hz)

/-- Original four physical tests and original relative mark ξ = w(y)b/z.
This is a genuine finite-measure estimate including atomic states and
positive marks across the mass stop. -/
theorem physical_relative_remainder {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c h k x y : ℝ), 0 < h → ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      0 < mass (weightedLaw c h k x μ) → ∀ b : ℝ, 0 ≤ b → ∀ i : Fin 4,
      let z := mass (weightedLaw c h k x μ)
      let ξ := Unified.Theory09.weight h k x y * b / z
      let F := fun t => shapeTests (Bsharp x₀ β P) originalG originalK (weightedLaw c h k x (μ+atom t y)) i
      abs (F b-F 0) ≤ 4*M*z*ξ ∧
      abs (F b-F 0-b*derivWithin F (Ici 0) 0) ≤ 15*M*z*min ξ (ξ^2) := by
  obtain ⟨M,hM,hm⟩ := Bsharp_curve_remainder hx hβ P
  refine ⟨M,hM,?_⟩
  intro c h k x y hh μ inst hz b hb i z ξ F
  let ν := weightedLaw c h k x μ
  let ty := shapeCoordinate c h x y
  let w := Unified.Theory09.weight h k x y
  let f := fun t => atomCurve (Bsharp x₀ β P) z (lin ν originalG) (quad ν originalK) (originalG ty)
    (lin ν (fun t => originalK t ty)+lin ν (originalK ty)) 1 t i
  let _ := weightedLaw_finite c h k x hh μ
  have hL : abs (lin ν originalG) ≤ z := lin_unit_bound ν originalG_bound
  have hQ : abs (quad ν originalK) ≤ z^2 := quad_unit_bound ν originalK_bound
  have hg := originalG_bound ty
  rw [Real.norm_eq_abs] at hg
  have hS : abs (lin ν (fun t => originalK t ty)+lin ν (originalK ty)) ≤ 2*z := by
    refine (abs_add_le _ _).trans ?_
    have h₁ := lin_unit_bound ν (fun t => originalK_bound t ty)
    have h₂ := lin_unit_bound ν (originalK_bound ty)
    change abs (lin ν (fun t => originalK t ty)) ≤ z at h₁
    change abs (lin ν (originalK ty)) ≤ z at h₂
    linarith
  have hw : 0 ≤ w := Unified.Theory09.weight_nonneg hh k x y
  have hξ : 0 ≤ ξ := div_nonneg (mul_nonneg hw hb) hz.le
  have he : w*b = z*ξ := by
    change w*b = z*(w*b/z)
    exact (mul_div_cancel₀ _ hz.ne').symm
  have hF (t : ℝ) (ht : 0 ≤ t) : F t = f (w*t) := congrArg (fun a : Fin 4 → ℝ => a i)
    (original_atomCurve c h k x y hh ht μ (Bsharp x₀ β P) hz)
  have hder := (physical_right_deriv hx hβ P c h k x y hh μ hz i (b := 0) le_rfl).derivWithin
    (uniqueDiffWithinAt_Ici 0)
  change derivWithin F (Ici 0) 0 = deriv f (w*0)*w at hder
  obtain ⟨hraw,hrem⟩ := hm hz (mul_nonneg hw hb) hL hQ hg hS (by norm_num : abs (1:ℝ) ≤ 1) i
  change abs (f (w*b)-f 0) ≤ 4*M*(w*b) at hraw
  change abs (f (w*b)-f 0-w*b*deriv f 0) ≤ min (8*M*(w*b)) (15*M/z*(w*b)^2) at hrem
  -- Replace the actual state function by the exact curve only on b≥0.
  rw [hF b hb,hF 0 le_rfl,hder,mul_zero]
  constructor
  · calc
      abs (f (w*b)-f 0) ≤ 4*M*(w*b) := hraw
      _ = 4*M*z*ξ := by rw [he]; ring
  · have hcomp : b*(deriv f 0*w) = w*b*deriv f 0 := by ring
    rw [hcomp]
    refine hrem.trans ?_
    rw [he,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 15*M*z)]
    apply min_le_min
    · nlinarith [mul_nonneg hM (mul_nonneg hz.le hξ)]
    · have hE : 15*M/z*(z*ξ)^2 = 15*M*z*ξ^2 := by field_simp
      exact hE.le


/-- Right second derivative of the actual atom-inserted finite measure
functional (Gaussian mark variation), including the two physical heat
weight factors. -/
theorem physical_right_second {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X])
    (c h k x y : ℝ) (hh : 0 < h) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hz : 0 < mass (weightedLaw c h k x μ)) (i : Fin 4) :
    let ν := weightedLaw c h k x μ
    let ty := shapeCoordinate c h x y
    let B := Bsharp x₀ β P
    let w := Unified.Theory09.weight h k x y
    let F := fun t => shapeTests B originalG originalK (weightedLaw c h k x (μ+atom t y)) i
    HasDerivWithinAt (fun t => derivWithin F (Ici 0) t)
      (w^2 * curveSecond B (mass ν) (lin ν originalG) (quad ν originalK) (originalG ty)
        (lin ν (fun t => originalK t ty)+lin ν (originalK ty)) 1 0 i) (Ici 0) 0 := by
  intro ν ty B w F
  let f := fun t => atomCurve B (mass ν) (lin ν originalG) (quad ν originalK) (originalG ty)
    (lin ν (fun t => originalK t ty)+lin ν (originalK ty)) 1 t i
  let J := curveSecond B (mass ν) (lin ν originalG) (quad ν originalK) (originalG ty)
    (lin ν (fun t => originalK t ty)+lin ν (originalK ty)) 1 0 i
  have hF : HasDerivAt (deriv f) J 0 :=
    Bsharp_curve_second hx hβ P (z := mass ν) (r := 0) (L := lin ν originalG) (Q := quad ν originalK)
      (g := originalG ty) (S := lin ν (fun t => originalK t ty)+lin ν (originalK ty)) (k := 1)
      (by simpa using hz) i
  have hW : HasDerivAt (fun t : ℝ => w*t) w 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul w
  have hF' : HasDerivAt (deriv f) J (w*0) := by simpa using hF
  have hComp : HasDerivAt (fun t => deriv f (w*t)*w) (w^2*J) 0 := by
    convert (hF'.comp (h := fun t => w*t) 0 hW).mul_const w using 1
    · ext t; simp [Function.comp_def,mul_comm]
    · ring
  apply hComp.hasDerivWithinAt.congr
  · intro t ht
    exact (physical_right_deriv hx hβ P c h k x y hh μ hz i ht).derivWithin
      ((uniqueDiffOn_Ici 0).uniqueDiffWithinAt ht)
  · exact (physical_right_deriv hx hβ P c h k x y hh μ hz i (b := 0) le_rfl).derivWithin
      (uniqueDiffWithinAt_Ici 0)

#print axioms physical_right_second

#print axioms physical_right_deriv
#print axioms physical_relative_remainder

#print axioms Bsharp_curve_remainder

#print axioms curve_jet_bounds
#print axioms Bsharp_curve_first
#print axioms Bsharp_curve_second
end Unified.DotTakeover.ShapeGenerator
