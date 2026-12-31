import Unified.Hit27.HitConditional27
import Mathlib.Analysis.SpecificLimits.Basic

/- Fixed-grid uniformity in the centre and every possible hit index.
   The error is selected before the terminal probability space and the
   hitting rule. No change of ordinary law is made here. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30
open Unified.Local17.Physical (powerIndex)
universe w

variable {u R x b Δ α γ : ℝ}

def hitFamily (R u b : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ x : ℝ, |x| ≤ 2 ∧ f = test x R u b}

theorem uniform_decay (R u b : ℝ) : UniformDecay (hitFamily R u b) := by
  intro ε hε
  refine ⟨2+3/4*R*√u,?_⟩
  rintro f ⟨x,hx,rfl⟩ y hy
  have he : y ∉ Metric.ball x (3/4*R*√u) := by
    intro hm
    have h : |y-x| < 3/4*R*√u := by rw [← Real.dist_eq]; exact hm
    have hh := abs_add_le (y-x) x
    rw [sub_add_cancel] at hh
    linarith
  rw [test,indicator_of_notMem he]
  exact hε.le

theorem grid_lag (hu : 0 < u) (hd : 0 < Δ) (s₁ : ℝ) (i : Fin ⌊lag u/Δ⌋₊) :
    lag u ≤ (s₁+u+2*lag u)-(s₁+u+i.val*Δ) ∧
      (s₁+u+2*lag u)-(s₁+u+i.val*Δ) ≤ 2*lag u := by
  have h : (i.val:ℝ) ≤ lag u/Δ := (Nat.cast_le.mpr i.isLt.le).trans
    (Nat.floor_le (div_nonneg (lag_pos hu).le hd.le))
  have hi := (le_div_iff₀ hd).mp h
  have hj : 0 ≤ (i.val:ℝ)*Δ := by positivity
  constructor <;> linarith

theorem index_nonneg (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    0 ≤ powerIndex α γ := by
  have ha₀ : 0 < α := zero_lt_one.trans ha.1
  unfold powerIndex
  exact div_nonneg (by linarith [ha.2])
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (mul_le_of_le_one_right ha₀.le hg.2.le)))

/-- A fixed-grid remainder defined even at the finitely many initial indices
    for which no bound is needed. -/
theorem vanishing_error {D : ℕ → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, D n ε) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, D n (e n) := by
  let S (n : ℕ) := {ε : ℝ | 0 < ε ∧ D n ε}
  have hlo (n) : BddBelow (S n) := ⟨0,fun _ hε => hε.1.le⟩
  have pick (n : ℕ) : ∃ ε : ℝ, 0 ≤ ε ∧ ((S n).Nonempty →
      ε ∈ S n ∧ ε < sInf (S n) + 1/((n:ℝ)+1)) := by
    by_cases hs : (S n).Nonempty
    · obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt hs
        (lt_add_of_pos_right (sInf (S n)) (by positivity : 0 < 1/((n:ℝ)+1)))
      exact ⟨t,ht.1.le,fun _ => ⟨ht,ht'⟩⟩
    exact ⟨0,le_rfl,fun h' => (hs h').elim⟩
  choose e he hp using pick
  refine ⟨e,he,?_,?_⟩
  · refine tendsto_order.mpr ⟨fun t ht => .of_forall fun n => ht.trans_le (he n),?_⟩
    intro t ht
    have hhalf := half_pos ht
    filter_upwards [h _ hhalf,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hhalf)] with n hn hn'
    have hs : t/2 ∈ S n := ⟨hhalf,hn⟩
    exact (hp n ⟨_,hs⟩).2.trans ((add_lt_add_of_le_of_lt (csInf_le (hlo n) hs) hn').trans_eq
      (add_halves t))
  filter_upwards [h 1 zero_lt_one] with n hn
  exact (hp n ⟨1,zero_lt_one,hn⟩).1.2

theorem simultaneous_short (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u R b : ℝ), 0 < u →
      ∀ (J : ℕ) (v : Fin J → ℝ), (∀ i, 0 < v i) →
      ∀ (Q : Fin J → ℕ → Terminal), (∀ i n μ, IsProbabilityMeasure (Q i n μ)) →
      (∀ i, PowerLimit.{w} (Q i) α γ (v i)) →
      (∀ i n, OrdinaryMean (Q i n) (v i)) →
      (∀ i n f, f ∈ hitFamily R u b →
        Decreases (value (Q i n) f) ∧ ProductBound (value (Q i n) f)) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ i, ∀ x : ℝ, |x| ≤ 2 →
          ShortError (Q i n) (test x R u b) (v i) (powerIndex α γ+1/2) C (e n) := by
  obtain ⟨C,hC,H⟩ := short_laplace.{w} ha hg
  refine ⟨C,hC,?_⟩
  intro u R b hu J v hv Q hp hlim hm horder
  have hh : ∀ f ∈ hitFamily R u b, Test f (((u^b)^2)⁻¹) := by
    rintro f ⟨x,_,rfl⟩
    exact test_ok hu x R b
  refine vanishing_error (D := fun n ε => ∀ i, ∀ x : ℝ, |x| ≤ 2 →
    ShortError (Q i n) (test x R u b) (v i) (powerIndex α γ+1/2) C ε) ?_
  intro ε hε
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [H (v i) (hv i) (Q i) (hp i) (hlim i) (hm i) _ _ hh
    (uniform_decay R u b) (horder i) ε hε] with n hn
  intro x hx μ ν
  exact (hn _ ⟨x,hx,rfl⟩ μ ν).2

end Unified.Hit27
