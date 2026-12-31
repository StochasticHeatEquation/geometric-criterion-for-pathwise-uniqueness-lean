import Unified.ManyLog.Windows

/-! Uniform errors on the ordinary pair. The sampling mass in the
denominator below is never replaced by an increment mass. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open G23.Sampling Unified.Local17.Physical
universe u₁
variable {α γ : ℝ}

namespace Ordinary
variable (p : Ordinary.{u₁} α γ)

def unitStart : Prop :=
  p.inc.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 ∧ (p.inc.mass:ℝ) ≤ 1

def origin (w : Windows) : Prop :=
  p.unitStart ∧ heat p.base (2*w.H+4) 0 ≤ w.C₂
def secondStart (w : Windows) : Prop :=
  p.unitStart ∧ heat p.base w.H 0 ≤ w.C₀

def firstObs (w : Windows) : ℝ :=
  ∫ ω, ({z | heat (p.lowerAt 1 z) w.H 0 ≤ w.C₀ ∧
      w.first ≤ ball (p.upperAt 1 z) 0 1} : Set p.Ω).indicator
    (fun z => ball (p.gap 1 z) 0 1) ω ∂p.P

def secondObs (w : Windows) (v q : ℝ) : ℝ :=
  ∫ ω, ({z | ball (p.lowerAt v z) 0 w.R ≤ w.C₁*q ∧
      heat (p.lowerAt v z) 2 0 ≤ w.C₁} : Set p.Ω).indicator
    (fun z => ball (p.gap v z) 0 (w.R/4)) ω ∂p.P

def firstErr (w : Windows) := max 0 (w.first * (p.inc.mass:ℝ) - p.firstObs w)
def secondErr (w : Windows) (v q : ℝ) :=
  max 0 (w.second*q*(p.inc.mass:ℝ) - p.secondObs w v q)

/-- Dimensionless remainder inside F_Y( C v^(-a) ν(1) + e ).
At v>0 the integrand defining F_Y is strictly positive. The center is physical. -/
def lapErr (w : Windows) (v radius height y : ℝ) :=
  let F := ∫ ω, Real.exp (-(ball (p.lowerAt v ω) y radius / height)) ∂p.P
  let F' := ∫ ω, Real.exp (-(ball (p.upperAt v ω) y radius / height)) ∂p.P
  max 0 ((F - F')/F - w.lap*v^(-exponentA α γ)*(p.inc.mass:ℝ))

theorem second_le (w : Windows) (v q : ℝ) :
    w.second*q*(p.inc.mass:ℝ) - p.secondErr w v q ≤ p.secondObs w v q := by
  unfold secondErr
  linarith [le_max_right (0:ℝ) (w.second*q*(p.inc.mass:ℝ)-p.secondObs w v q)]
end Ordinary

/-- Uniformity for all eligible ordinary starts and all small regularizations.
The underlying driver is the same for both members of each ordered pair. -/
def Vanishes (admiss : Ordinary.{u₁} α γ → Prop) (error : Ordinary.{u₁} α γ → ℝ) :=
  ∀ ζ : ℝ, 0 < ζ → ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
    ∀ p : Ordinary.{u₁} α γ, Within δ R p.coef.ξ p.coef.A →
      admiss p → |error p| ≤ ζ

/-- Only the physical translates |y| ≤ 2 ever occur. -/
def Short (α γ : ℝ) (w : Windows) (t r z : ℝ) :=
  ∀ ζ : ℝ, 0 < ζ → ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
    ∀ p : Ordinary.{u₁} α γ, Within δ R p.coef.ξ p.coef.A →
      ∀ y : ℝ, |y| ≤ 2 → |p.lapErr w t r z y| ≤ ζ

structure Errors (α γ : ℝ) (w : Windows) : Prop where
  short : ∀ t r z : ℝ, 0 < t → 0 < r → 0 < z → Short.{u₁} α γ w t r z
  first : Vanishes (fun p : Ordinary.{u₁} α γ => p.origin w) (fun p => p.firstErr w)
  second : ∀ v q : ℝ, v ∈ Icc (1:ℝ) 2 → q ∈ Ioc (0:ℝ) 1 →
    Vanishes (fun p : Ordinary.{u₁} α γ => p.secondStart w) (fun p => p.secondErr w v q)

/-- Each normalized error is recorded with factor 1. The physical mass
conversion is made explicitly at the use of the visit estimate. -/
def profile (s M : ℝ) (hs : 0 < s) (hM : 0 ≤ M)
    (admiss : Ordinary.{u₁} α γ → Prop) (error : Ordinary.{u₁} α γ → ℝ)
    (hsmall : Vanishes admiss error) : Profile.{u₁+1} where
  Θ := Ordinary.{u₁} α γ
  k := powerIndex α γ
  s := s
  s_pos := hs
  c := 1
  c_pos := zero_lt_one
  M := M
  M_nonneg := hM
  eligible ξ A p _ := p.realizes ξ A ∧ admiss p
  error _ _ p _ := error p
  small ζ hζ := by
    obtain ⟨δ,R,hδ,hR,h⟩ := hsmall ζ hζ
    refine ⟨δ,R,hδ,hR,?_⟩
    rintro ξ A p y hξ hle hin _ ⟨⟨rfl,rfl⟩,hp⟩
    exact h p ⟨hξ,hle,hin⟩ hp

/-- Physical, translated tests use unit time scale. Undo the deterministic
shift in the active interval inside eligibility. No translation law of a
new stochastic process is needed. -/
def lapProfile {w : Windows} {t r z : ℝ} (M : ℝ) (hm : 0 ≤ M) (hm' : M ≤ 2)
    (h : Short.{u₁} α γ w t r z) : Profile.{u₁+1} where
  Θ := Ordinary.{u₁} α γ
  k := powerIndex α γ
  s := 1
  s_pos := zero_lt_one
  c := 1
  c_pos := zero_lt_one
  M := M
  M_nonneg := hm
  eligible ξ A p y := p.coef.ξ = ξ ∧ zoom 1 y p.coef.A = A
  error _ _ p y := p.lapErr w t r z y
  small ζ hζ := by
    obtain ⟨δ,R,hδ,hR,hs⟩ := h ζ hζ
    refine ⟨δ,M+R,hδ,add_pos_of_nonneg_of_pos hm hR,?_⟩
    rintro ξ A p y hξ hle hin hy ⟨rfl,rfl⟩
    apply hs p ⟨hξ,hle,?_⟩ y (hy.trans hm')
    intro x hx
    have ha : |x-y| ≤ M+R := by
      simpa only [add_comm R M] using
        (abs_sub x y).trans (add_le_add (abs_le.mpr hx) hy)
    have hx' : y + Real.sqrt 1 * (x-y) ∈ p.coef.A := hin (abs_le.mp ha)
    simpa only [Real.sqrt_one,one_mul,add_sub_cancel] using hx'

namespace Errors
variable {w : Windows} (e : Errors.{u₁} α γ w) (d : Data α γ)

def terminal (N i : ℕ) : Profile.{u₁+1} :=
  lapProfile 1 zero_le_one (by norm_num)
    (e.short (h i) (Real.sqrt (h N)) ((h N)^exponentA α γ)
      (by unfold h; positivity) (by unfold h; positivity) (by unfold h; positivity))

def observe (i : ℕ) : Profile.{u₁+1} :=
  profile (w.u i) 2 (w.u_pos i) (by norm_num) _ _ e.first

def repeatVisit (i : ℕ) (l : Fin (w.J d i)) : Profile.{u₁+1} :=
  profile (w.u i) 2 (w.u_pos i) (by norm_num) _ _
    (e.second (w.dur d i l) (w.ht d i) (w.dur_ok d i l l.isLt) (w.height_ok d i))

def earlyTest (i : ℕ) (l : Fin (w.J d i)) : Profile.{u₁+1} :=
  lapProfile 2 (by norm_num) le_rfl
    (e.short (((l.val:ℝ)+1)*w.Δ d i) (w.R*w.r i/4) (w.η d i)
      (mul_pos (by positivity) (w.step_positive d i))
      (div_pos (mul_pos w.r0_pos (w.r_pos i)) (by norm_num)) (w.eta_positive d i))

def lateTest (i : ℕ) (l : Fin (w.J d i)) : Profile.{u₁+1} :=
  lapProfile 2 (by norm_num) le_rfl
    (e.short (2*tau (w.u i) - (l.val:ℝ)*w.Δ d i) (3*w.R*w.r i/4) (w.η d i^2)
      (w.last_positive d i l l.isLt)
      (by have hr := w.r0_pos; have hs := w.r_pos i; positivity)
      (pow_pos (w.eta_positive d i) _))

def terminals (N : ℕ) : List Profile.{u₁+1} :=
  (List.range' 3 (N+1-3)).map (e.terminal N)

def visits (i : ℕ) : List Profile.{u₁+1} :=
  e.observe i :: List.ofFn (e.repeatVisit d i)

def many (N : ℕ) : List Profile.{u₁+1} :=
  e.terminals N ++ (band N).toList.flatMap (e.visits d)

def upper (i : ℕ) : List Profile.{u₁+1} :=
  List.ofFn (e.earlyTest d i) ++ List.ofFn (e.lateTest d i)

def both (i : ℕ) : List Profile.{u₁+1} := e.many d i ++ e.upper d i

theorem visits_mem {N i : ℕ} (hi : i ∈ band N) {q : Profile.{u₁+1}}
    (hq : q ∈ e.visits d i) : q ∈ e.many d N :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr hi,hq⟩))

end Errors

/-- Exactly the conclusion returned by the accepted G23 diagonal, for one list. -/
def Small (p : ℕ → Pair.{u₁} α γ) (L : List Profile.{u₁+1}) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q ∈ L, ∀ θ : q.Θ, ∀ y, |y| ≤ q.M →
    q.eligible ((p n).coef.ξ / q.s^q.k) (zoom q.s y (p n).coef.A) θ y →
      |q.original (p n).coef.ξ (p n).coef.A θ y / (p n).m| < ε

theorem Small.restrict {p : ℕ → Pair.{u₁} α γ} {L L' : List Profile.{u₁+1}}
    (h : Small p L) (sub : ∀ q ∈ L', q ∈ L) : Small p L' :=
  fun ε hε => (h ε hε).mono fun _ hn q hq => hn q (sub q hq)

theorem Small.single {p : ℕ → Pair.{u₁} α γ} {L : List Profile.{u₁+1}}
    (h : Small p L) {q : Profile.{u₁+1}} (hq : q ∈ L) : Small p [q] :=
  h.restrict fun _ ha => (List.mem_singleton.mp ha).symm ▸ hq

/-- Physical cost of the normalized ordinary error, uniformly over centers
and starts. z=0 is allowed. -/
theorem Small.second {w : Windows} {e : Errors.{u₁} α γ w} {d : Data α γ}
    {p : ℕ → Pair.{u₁} α γ} {i : ℕ} {l : Fin (w.J d i)}
    (h : Small p [e.repeatVisit d i l]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 2 → ∀ o : Ordinary.{u₁} α γ,
      o.realizes ((p n).coef.ξ / (w.u i)^powerIndex α γ) (zoom (w.u i) x (p n).coef.A) →
      o.secondStart w →
      w.massUnit α γ i * (o.secondErr w (w.dur d i l) (w.ht d i) / (p n).m) ≤ ε := by
  have hp := w.mass_pos α γ i
  filter_upwards [h (ε / w.massUnit α γ i) (div_pos hε hp)] with n hn
  intro x hx o hm ho
  have he := hn (e.repeatVisit d i l) List.mem_cons_self o x hx ⟨hm,ho⟩
  change |1 * o.secondErr w (w.dur d i l) (w.ht d i) / (p n).m| < ε / w.massUnit α γ i at he
  rw [one_mul] at he
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp ((le_abs_self _).trans he.le)

end Unified.ManyLog
