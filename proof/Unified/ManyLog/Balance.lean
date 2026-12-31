import Unified.ManyLog.Grid
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-! Fixed finite grids only. No exchange of limits in i and n. -/
noncomputable section
open Filter Topology Finset
namespace Unified.ManyLog

/-- The right side dominates the left side up to a vanishing additive loss. -/
def Below (f g : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, f n - e n ≤ g n

namespace Below
variable {f g h' : ℕ → ℝ}

theorem trans (hf : Below f g) (hg : Below g h') : Below f h' := by
  obtain ⟨e,he,le⟩ := hf
  obtain ⟨d,hd,ld⟩ := hg
  refine ⟨fun n => e n + d n, by simpa using he.add hd, ?_⟩
  filter_upwards [le,ld] with n hn hm
  linarith

theorem scale (hf : Below f g) {d : ℝ} (hd : 0 ≤ d) :
    Below (fun n => d * f n) (fun n => d * g n) := by
  obtain ⟨e,he,le⟩ := hf
  refine ⟨fun n => d * e n, by simpa using he.const_mul d, ?_⟩
  filter_upwards [le] with n hn
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hn hd

theorem sum {ι : Type*} (s : Finset ι) {x y : ι → ℕ → ℝ}
    (hxy : ∀ i ∈ s, Below (x i) (y i)) :
    Below (fun n => ∑ i ∈ s, x i n) (fun n => ∑ i ∈ s, y i n) := by
  classical
  let e : ι → ℕ → ℝ := fun i =>
    if hi : i ∈ s then Classical.choose (hxy i hi) else fun _ => 0
  have spec (i) (hi : i ∈ s) :
      Tendsto (e i) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, x i n - e i n ≤ y i n := by
    simpa only [e,dite_eq_left hi] using Classical.choose_spec (hxy i hi)
  refine ⟨fun n => ∑ i ∈ s, e i n, ?_, ?_⟩
  · simpa using tendsto_finsetSum s (fun i hi => (spec i hi).1)
  · have hall : ∀ᶠ n in atTop, ∀ i ∈ s, x i n - e i n ≤ y i n :=
      (eventually_all_finset s).mpr fun i hi => (spec i hi).2
    filter_upwards [hall] with n hn
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hn

theorem tolerance (hf : Below f g) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, f n - δ ≤ g n := by
  obtain ⟨e,he,le⟩ := hf
  filter_upwards [le,he.eventually (gt_mem_nhds hd)] with n hn hδ
  exact (sub_le_sub_left hδ.le _).trans hn
end Below

def average (J : ℕ) (η : ℝ) (S : ℕ → ℕ → ℝ) (n : ℕ) :=
  ((J:ℝ)*η)⁻¹ * ∑ l ∈ range J, S l n

theorem one_grid {J : ℕ} {η W c₁ c₂ : ℝ} {A E : ℕ → ℝ} {S : ℕ → ℕ → ℝ}
    (hj : 1 ≤ J) (he : 0 < η) (hw : 0 < W) (hc : 0 < c₂)
    (first : Below (fun n => c₁ * A n) E)
    (second : ∀ l < J, Below (fun n => c₂ * η * W * E n) (S l)) :
    Below (fun n => c₂ * c₁ * (W * A n)) (average J η S) := by
  have hj' : (0:ℝ) < J := by exact_mod_cast (show 0 < J from hj)
  have all := Below.sum (range J)
    (x := fun _ n => c₂ * η * W * E n) (y := S)
    (fun l hl => second l (mem_range.mp hl))
  have gain : Below (fun n => c₂ * W * E n) (average J η S) := by
    have hs := all.scale (inv_nonneg.mpr (mul_pos hj' he).le)
    have eid : (fun n => ((J:ℝ)*η)⁻¹ * ∑ _l ∈ range J, c₂ * η * W * E n) =
        (fun n => c₂ * W * E n) := by
      funext n
      rw [sum_const,card_range,nsmul_eq_mul,inv_mul_eq_div,div_eq_iff (mul_pos hj' he).ne']
      ring
    rw [eid] at hs
    exact hs
  have hl := (first.scale (mul_pos hc hw).le).trans gain
  have eid : (fun n => c₂ * W * (c₁ * A n)) = (fun n => c₂ * c₁ * (W * A n)) :=
    funext fun _ => by ring
  rw [eid] at hl
  exact hl

theorem sum_grids {N : ℕ} {J : ℕ → ℕ} {η W : ℕ → ℝ} {cA c₁ c₂ : ℝ}
    {A E : ℕ → ℕ → ℝ} {S : ℕ → ℕ → ℕ → ℝ}
    (grid : ∀ i ∈ band N, 1 ≤ J i ∧ 0 < η i ∧ 0 < W i)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ancestor : Below (fun _ => cA * N) (fun n => ∑ i ∈ band N, W i * A i n))
    (first : ∀ i ∈ band N, Below (fun n => c₁ * A i n) (E i))
    (second : ∀ i ∈ band N, ∀ l < J i,
      Below (fun n => c₂ * η i * W i * E i n) (S i l)) :
    Below (fun _ => c₂ * c₁ * cA * N)
      (fun n => ∑ i ∈ band N, average (J i) (η i) (S i) n) := by
  have low := Below.sum (band N)
    (x := fun i n => c₂ * c₁ * (W i * A i n))
    (y := fun i => average (J i) (η i) (S i))
    (fun i hi => one_grid (grid i hi).1 (grid i hi).2.1 (grid i hi).2.2 hc₂
      (first i hi) (second i hi))
  have high := ancestor.scale (mul_pos hc₂ hc₁).le
  simp only [Finset.mul_sum,← mul_assoc] at high low
  exact high.trans low

/-- Fixed-scale uniform eventual upper form of the sample-upper conclusion. -/
def Upper (x : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ n in atTop, x i n < ε

theorem upper_of_limsup {x : ℕ → ℕ → ℝ}
    (hx : Tendsto (fun i => limsup (fun n => (x i n : EReal)) atTop) atTop (𝓝 0)) :
    Upper x := by
  intro ε he
  have he' : (0:EReal) < (ε:EReal) := by exact_mod_cast he
  filter_upwards [hx.eventually (gt_mem_nhds he')] with i hi
  exact (eventually_lt_of_limsup_lt hi).mono fun n hn => EReal.coe_lt_coe_iff.mp hn

theorem band_large {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ N in atTop, ∀ i ∈ band N, p i := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2*m)] with N hN
  intro i hi
  have him := (mem_Icc.mp hi).1
  exact hm i (by omega)

theorem incompatible {x : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (lo : ∀ᶠ N : ℕ in atTop, Below (fun _ => c * N) (fun n => ∑ i ∈ band N, x i n))
    (up : Upper x) : False := by
  obtain ⟨N,hn,hl,hu⟩ := ((eventually_ge_atTop 1).and
    (lo.and (band_large (up (c/4) (by positivity))))).exists
  have all : ∀ᶠ n in atTop, ∀ i ∈ band N, x i n < c/4 :=
    (eventually_all_finset _).mpr hu
  obtain ⟨n,lower,upper⟩ := ((hl.tolerance (show 0 < c/4 by positivity)).and all).exists
  have hsum : (∑ i ∈ band N, x i n) ≤ ((band N).card:ℝ) * (c/4) := by
    calc
      _ ≤ ∑ _i ∈ band N, c/4 := Finset.sum_le_sum (fun i hi => (upper i hi).le)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hsub : band N ⊆ range (N+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  have hcard : (band N).card ≤ N+1 := (card_le_card hsub).trans_eq (card_range _)
  have hcard' : ((band N).card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hcard
  have n1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hcard' hc.le, mul_le_mul_of_nonneg_left n1 hc.le]

end Unified.ManyLog
