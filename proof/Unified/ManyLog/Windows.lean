import Unified.ManyLog.Physical

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open Unified.Local17.Physical
universe u₁

/-- Chosen once in the order H, D, C₂, first window, second window.
c₀ is one half of the ordinary first-visit lower constant. -/
structure Windows where
  H : ℝ
  D : ℝ
  C₂ : ℝ
  C₀ : ℝ
  first : ℝ
  C₁ : ℝ
  R : ℝ
  second : ℝ
  lap : ℝ
  H_large : 32 ≤ H
  D_large : 2*(2*H+4) ≤ D
  C₂_pos : 0 < C₂
  C₀_pos : 0 < C₀
  first_pos : 0 < first
  C₁_pos : 0 < C₁
  R_large : 8 ≤ R
  second_pos : 0 < second
  lap_pos : 0 < lap

namespace Windows
variable {α γ : ℝ} (w : Windows) (d : Data α γ)

def u (i : ℕ) := unitTime w.D i
def r (i : ℕ) := Real.sqrt (w.u i)
def c₀ := w.first/2
def η (i : ℕ) := eta d.b (w.u i)
def Δ (i : ℕ) := step (exponentA α γ) d.b (w.u i)
def J (i : ℕ) := count (exponentA α γ) d.b (w.u i)
def massUnit (α γ : ℝ) (i : ℕ) := (w.u i) ^ exponentA α γ
def weight (α γ : ℝ) (i : ℕ) := (w.massUnit α γ i)⁻¹
def ht (i : ℕ) := w.η d i / w.massUnit α γ i
def s₀ (i : ℕ) (t : ℝ) := t - h i
def s₁ (i : ℕ) (t : ℝ) := s₀ i t + w.u i
def time (i l : ℕ) (t : ℝ) := w.s₁ i t + w.u i + (l:ℝ)*w.Δ d i
def dur (i l : ℕ) := 1 + (l:ℝ)*w.Δ d i / w.u i

theorem D_pos : 0 < w.D := by linarith [w.H_large,w.D_large]
theorem u_pos (i : ℕ) : 0 < w.u i := unitTime_pos w.D_pos i
theorem r_pos (i : ℕ) : 0 < w.r i := Real.sqrt_pos.mpr (w.u_pos i)
theorem r0_pos : 0 < w.R := by linarith [w.R_large]
theorem u_le (i : ℕ) : w.u i ≤ 1 := by
  have hd : 1 ≤ w.D := by linarith [w.H_large,w.D_large]
  have hh : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  exact (div_le_one w.D_pos).mpr ((inv_le_one_of_one_le₀ hh).trans hd)

theorem mass_pos (α γ : ℝ) (i : ℕ) : 0 < w.massUnit α γ i :=
  Real.rpow_pos_of_pos (w.u_pos i) _
theorem weight_pos (α γ : ℝ) (i : ℕ) : 0 < w.weight α γ i :=
  inv_pos.mpr (w.mass_pos α γ i)
theorem eta_positive (i : ℕ) : 0 < w.η d i := eta_pos _ (w.u_pos i)
theorem step_positive (i : ℕ) : 0 < w.Δ d i := step_pos _ _ (w.u_pos i)

theorem height_ok (i : ℕ) : w.ht d i ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (w.eta_positive d i) (w.mass_pos α γ i),
    (div_le_one (w.mass_pos α γ i)).mpr
      (Real.rpow_le_rpow_of_exponent_ge (w.u_pos i) (w.u_le i) d.a_lt_b.le)⟩

theorem J_large : Tendsto (w.J d) atTop atTop :=
  count_tendsto d.a_pos d.a_lt_b w.u_pos (unitTime_zero w.D)

theorem lag_le (i l : ℕ) (hl : l ≤ w.J d i) :
    (l:ℝ)*w.Δ d i ≤ tau (w.u i) :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (w.step_positive d i).le).trans
    (count_step_le _ _ (w.u_pos i))

theorem dur_ok (i l : ℕ) (hl : l < w.J d i) : w.dur d i l ∈ Icc (1:ℝ) 2 := by
  have hp := w.u_pos i
  have hq := w.step_positive d i
  have hu := (div_le_one hp).mpr ((w.lag_le d i l hl.le).trans (tau_le hp))
  exact ⟨le_add_of_nonneg_right (by positivity),by unfold dur; linarith⟩

theorem last_positive (i l : ℕ) (hl : l < w.J d i) :
    0 < 2*tau (w.u i) - (l:ℝ)*w.Δ d i := by
  linarith [tau_pos (w.u_pos i),w.lag_le d i l hl.le]

theorem ordered_times (i l : ℕ) (hl : l < w.J d i) {t : ℝ} (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
    0 ≤ s₀ i t ∧ s₀ i t < w.s₁ i t ∧ w.s₁ i t < w.time d i l t ∧
      w.time d i l t ≤ t ∧ t ≤ 2 := by
  have hp := w.u_pos i
  have hh : h i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu : 3 * w.u i ≤ h i := by
    have hd : 3 ≤ w.D := by linarith [w.H_large,w.D_large]
    exact (mul_le_mul_of_nonneg_right hd hp.le).trans_eq (mul_div_cancel₀ _ w.D_pos.ne')
  have hv := (w.lag_le d i l hl.le).trans (tau_le hp)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (w.step_positive d i).le
  unfold time s₁ s₀
  exact ⟨by linarith [ht.1],by linarith,by linarith,by linarith,by linarith [ht.2]⟩

/-- Endpoints are included as in the physical sampling convention. -/
def slab (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2, f t x

def bracket (p : Pair.{u₁} α γ) (f : ℝ → ℝ → p.Ω → ℝ) :=
  slab (fun t x => ∫ ω, f t x ω ∂p.Q)

variable (p : Pair.{u₁} α γ)
def A (i : ℕ) (t x : ℝ) : Set p.Ω :=
  {ω | heat (p.lowerAt (s₀ i t) ω) ((2*w.H+4)*w.u i) x ≤
    w.C₂*(w.u i)^powerIndex α γ}
def E (i : ℕ) (t x : ℝ) : Set p.Ω :=
  {ω | heat (p.lowerAt (w.s₁ i t) ω) (w.H*w.u i) x ≤ w.C₀*(w.u i)^powerIndex α γ ∧
    w.c₀ * w.massUnit α γ i ≤ ball (p.lowerAt (w.s₁ i t) ω) x (w.r i)}
def G (i l : ℕ) (t x : ℝ) : Set p.Ω :=
  {ω | ball (p.lowerAt (w.time d i l t) ω) x (w.R*w.r i) ≤ w.C₁*w.η d i ∧
    heat (p.lowerAt (w.time d i l t) ω) (2*w.u i) x ≤ w.C₁*(w.u i)^powerIndex α γ}

def ancestorAt (i : ℕ) (t x : ℝ) :=
  (w.A p i t x).indicator (p.piBall (s₀ i t) x (w.r i))
def firstAt (i : ℕ) (t x : ℝ) :=
  (w.E p i t x).indicator (p.piBall (w.s₁ i t) x (w.r i))
def S (i l : ℕ) (t x : ℝ) :=
  (w.E p i t x ∩ w.G d p i l t x).indicator
    (p.piBall (w.time d i l t) x (w.R*w.r i/4))
def W (i l : ℕ) (t x : ℝ) := p.piBall (w.time d i l t) x (w.R*w.r i/2)

def ancestor (i : ℕ) := bracket p (w.ancestorAt p i)
def firstMass (i : ℕ) := bracket p (w.firstAt p i)
def sample (i l : ℕ) := bracket p (w.S d p i l)

def values (q : ℕ → Pair.{u₁} α γ) (i : ℕ) :=
  average (w.J d i) (w.η d i) (fun l n => w.sample d (q n) i l)
end Windows
end Unified.ManyLog
