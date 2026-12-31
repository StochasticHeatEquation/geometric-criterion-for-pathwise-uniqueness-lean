import Unified.Local17.RelativeDecay
import Unified.Local17.LimitEigen

/-!
Uniform form of normalized-resolvent-bounds (25b7dffd). The index type may
collect all triples (l,D,h) satisfying the resolvent conditions. On the
nonzero state space only Y,Z, their comparison and the weighted distance
are used. The zero state is adjoined for the seminorm.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {E : Type*} {ι : Type*} {Y Z : E → ℝ} {r q M C η θ : ℝ}
    {d : Option E → Option E → ℝ} {f : ι → E → ℝ}

def CombinedBound (V : E → ℝ) (w : Option E → Option E → ℝ) (f : E → ℝ) (B : ℝ) : Prop :=
  ∃ N S : ℝ, 0 ≤ N ∧ 0 ≤ S ∧ N + S ≤ B ∧ (∀ x, |f x| ≤ N * V x) ∧ Osc w f S

theorem decay_limit {g : ℕ → E → ℝ} {F : E → ℝ} (dec : RelativeDecay Y Z g)
    (lim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (F x))) :
    RelativeDecay Y Z (fun _ : Unit => F) := by
  intro ε he
  filter_upwards [dec ε he] with L hL
  intro _ x hx
  exact le_of_tendsto (lim x) (.of_forall fun n => hL n x hx)

variable [MeasurableSpace E] {P : Kernel E E} {l D : ι → ℝ} {h : ι → E → ℝ}

theorem normalized_resolvent_bounds
    (my : Measurable Y) (mz : Measurable Z)
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 < Z x) (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (hd : ∀ x y, 0 ≤ d x y)
    (hz' : ∀ x y, |extZero Z x - extZero Z y| ≤ Real.sqrt 128 * d x y)
    (sub : ∀ x, P x univ ≤ 1) (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M)
    (sm : Smoothing P (mainWeight Y Z) (modulus Y d θ))
    (drift : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act P (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x)
    (hc : 0 < C) (he : η ∈ Ioo (0 : ℝ) 1) (iy : ∀ x, Integrable Y (P x))
    (moment : ∀ x, act P Y x ≤ C * Z x ^ (1-η) * Y x ^ η)
    (hs : ∀ i, admissibleSum P Y Z r (l i) (D i) (h i)) :
    (∃ S : ℝ, 0 ≤ S ∧ ∀ i, Osc (modulus Y d θ) (normalize (D i) (h i)) S ∧
       CombinedBound (mainWeight Y Z) (modulus Y d θ) (normalize (D i) (h i)) (1+S)) ∧
    RelativeDecay Y Z (fun i => normalize (D i) (h i)) := by
  have rp := hq.trans_lt hr
  have zn (x) := (hz x).le
  have yn (x) := (hy x).le
  have jn (x) : 0 ≤ (probe ∘ Z) x := (probe_bounds (zn x)).1
  have mv := weight_pos hy zn (1/4) 8
  have ji := probe_iterable mz zn sub
  have vi := integrable_weight my mz hy zn sub iy
    (show (1/4 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) 8
  constructor
  · have w0 (x y) : 0 ≤ modulus Y d θ x y := by
      have hx (a : Option E) : 0 ≤ extZero Y a := by cases a <;> simp [extZero, yn]
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hx x, hx y]) _)
        (Real.rpow_nonneg (hd _ _) _)
    obtain ⟨S, sp, ho⟩ := normalized_seminorm rp w0 mv (measurable_probe mz) jn ji
      (by positivity) (probe_osc ht yn zn hd hz') sm
    refine ⟨S, sp, ?_⟩
    intro i
    obtain ⟨hl, hD, hn, t⟩ := hs i
    have b := (ho _ _ _ hl hD hn t).2
    exact ⟨b, 1, S, zero_le_one, sp, le_rfl,
      (hn.normalize_one (zero_lt_one.trans_le hD)).bound mv, b⟩
  · have iw (u : ℝ) (hu : u ∈ ({1/8, 3/8} : Set ℝ)) (x) :
        Integrable (auxWeight Y Z u) (P x) := by
      have up : u ∈ Icc (0 : ℝ) 1 := by
        rcases (show u = 1/8 ∨ u = 3/8 from hu) with rfl|rfl <;> constructor <;> norm_num
      exact integrable_weight my mz hy zn sub iy up 12 x
    obtain ⟨B, bp, hB⟩ := resolvent_weight_domination mz hy zn hyz sub hq hr hm iw drift
    refine relative_decay hy hz bp hc he rp (fun i x => (hB _ _ _ (hs i) x).2) ?_
    intro i x
    obtain ⟨hl, hD, hn, t⟩ := hs i
    have dp := zero_lt_one.trans_le hD
    have lp := rp.trans hl
    have pt := t.pointwise mv
    have b (y) : 0 ≤ normalize (D i) (h i) y ∧ normalize (D i) (h i) y ≤ mainWeight Y Z y := by
      obtain ⟨lo, le, hi⟩ := normalized_bounds mv jn lp dp hn pt 0 y
      exact ⟨lo.trans le, hi⟩
    have pos : 0 < C * Z x ^ (1-η) * Y x ^ η :=
      mul_pos (mul_pos hc (Real.rpow_pos_of_pos (hz x) _)) (Real.rpow_pos_of_pos (hy x) _)
    have smal := small_moment_bound sub iy hy zn b x pos (moment x)
    rw [normalized_recursion (measurable_probe mz) jn mv vi ji lp dp hn pt x, smallZ]
    exact add_le_add ((div_le_self (jn x) hD).trans (probe_bounds (zn x)).2.1)
      ((mul_le_mul_of_nonneg_left smal (inv_nonneg.mpr lp.le)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ rp hl.le) (by positivity)))

end Unified.Local17
