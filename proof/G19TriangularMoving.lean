import G19TriangularLp

open MeasureTheory Set Filter Unified
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab

def cap (k : ℕ) : G23.Coeff 1 where
  val _ u := min u (k:ℝ)
  meas := (measurable_snd.max measurable_const).min measurable_const
  zero _ := min_eq_left (Nat.cast_nonneg _)
  holder := by
    intro y a b _ _
    rw [Real.rpow_one]
    have e (x z : ℝ) : min x (k:ℝ)-min z (k:ℝ) ≤ |x-z| := by
      rcases le_total z (k:ℝ) with h|h
      · rw [min_eq_left h]
        linarith [min_le_left x (k:ℝ),le_abs_self (x-z)]
      · rw [min_eq_right h]
        exact (sub_nonpos.mpr (min_le_right ..)).trans (abs_nonneg _)
    have h := e b a
    rw [abs_sub_comm] at h
    exact abs_le.mpr ⟨by linarith,e a b⟩

theorem cap_pt (y u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => (cap k).val y u) atTop
      (𝓝 ((G23.Fields.power zero_lt_one le_rfl).val y u)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge u
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have e : u ≤ (k:ℝ) := hN.trans (Nat.cast_le.mpr hk)
  simp [cap,min_eq_left e,G23.Fields.power,G23.Fields.regular]

theorem moving_lift {q p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {b : ℝ}
    (c : ℕ → G23.Coeff b) (d : G23.Coeff b)
    (pt : ∀ y u, 0 ≤ u → Tendsto (fun k => (c k).val y u) atTop (𝓝 (d.val y u)))
    (hb : 0 < b) (eq : q = p * ENNReal.ofReal b) (hp : p ≠ ∞)
    {n : ℕ} {I : Type*} {l : Filter I} {k : I → ℕ} (hk : Tendsto k l atTop)
    {x : I → Lp ℝ q (Clock.spaceTime n)} {x₀ : Lp ℝ q (Clock.spaceTime n)}
    (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => (c (k i)).lift hb eq measurable_snd (x i)) l
      (𝓝 (d.lift hb eq measurable_snd x₀)) := by
  have s := (tendsto_iff_dist_tendsto_zero.mp hx).rpow_const_nhds_zero hb
  have f := tendsto_iff_dist_tendsto_zero.mp
    ((G23.Coeff.lift_tendsto c d pt hb eq hp measurable_snd x₀).comp hk)
  have u := s.add f
  rw [zero_add] at u
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => dist_nonneg) (fun i => ?_)
  exact (dist_triangle _ ((c (k i)).lift hb eq measurable_snd x₀) _).trans
    (add_le_add ((c (k i)).lift_dist hb eq measurable_snd (x i) x₀) le_rfl)

namespace Range

variable (r : Range)
theorem oneEq : r.mid = r.mid * ENNReal.ofReal 1 := by simp

def bounded (n k : ℕ) (x : Space) := (cap k).lift zero_lt_one r.oneEq
  measurable_snd (r.component n x)

theorem bounded_ae (n k : ℕ) (x : Space) :
    ⇑(r.bounded n k x) =ᵐ[Clock.spaceTime n] fun z => min (value (read x) z) (k:ℝ) := by
  refine ((cap k).lift_ae zero_lt_one r.oneEq measurable_snd _).trans ?_
  filter_upwards [r.component_ae n x] with z hz
  simp only [G23.Coeff.field,cap,hz,value,max_eq_left (NNReal.coe_nonneg _)]

theorem bounded_cont (n k : ℕ) : Continuous (r.bounded n k) :=
  (lift_cont (cap k) zero_lt_one r.oneEq n).comp (r.component_cont n)

theorem bounded_limit (n : ℕ) {I : Type*} {l : Filter I} {k : I → ℕ}
    (hk : Tendsto k l atTop) {x : I → Space} {x₀ : Space} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => r.bounded n (k i) (x i)) l (𝓝 (r.component n x₀)) := by
  let c := G23.Fields.power zero_lt_one le_rfl
  have e : c.lift zero_lt_one r.oneEq measurable_snd (r.component n x₀) =
      r.component n x₀ := by
    apply Lp.ext
    filter_upwards [c.lift_ae zero_lt_one r.oneEq measurable_snd (r.component n x₀),
      r.component_ae n x₀] with z hz he
    rw [hz]
    simp only [c,G23.Fields.power_field,he,value,max_eq_right (NNReal.coe_nonneg _),
      Real.rpow_one]
  have a := moving_lift cap c cap_pt zero_lt_one r.oneEq r.finite hk
    (((r.component_cont n).tendsto x₀).comp hx)
  rw [e] at a
  exact a

def tilt (k : ℕ) : G23.Coeff r.α⁻¹ :=
  G23.Fields.regular r.inv_pos' r.inv_le (by positivity : (0:ℝ) ≤ 1/(k:ℝ))
    (show MeasurableSet (Icc (-(k:ℝ)) (k:ℝ)) from measurableSet_Icc)

theorem tilt_pt (y u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => (r.tilt k).val y u) atTop
      (𝓝 ((G23.Fields.power r.inv_pos' r.inv_le).val y u)) := by
  refine G23.Fields.regular_limit r.inv_pos' r.inv_le
    (ξ:=fun k : ℕ => 1/(k:ℝ)) (fun _ => by positivity) tendsto_one_div_atTop_nhds_zero_nat
    (A:=fun k : ℕ => Icc (-(k:ℝ)) (k:ℝ)) (fun _ => measurableSet_Icc) ?_ y u hu
  intro R _
  obtain ⟨N,hN⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop N] with k hk
  have h : R ≤ (k:ℝ) := hN.trans (Nat.cast_le.mpr hk)
  exact Icc_subset_Icc (neg_le_neg h) h

def truncated (n k : ℕ) (x : Space × Space) : Lp ℝ r.out (Clock.spaceTime n) :=
  (r.tilt k).lift r.inv_pos' r.rootEq measurable_snd
    (r.powerJ n (r.bounded n k x.1 + r.bounded n k x.2) - r.powerJ n (r.bounded n k x.1))

theorem truncated_cont (n k : ℕ) : Continuous (r.truncated n k) := by
  have h1 : Continuous (fun x : Space × Space => r.bounded n k x.1) :=
    (r.bounded_cont n k).comp continuous_fst
  have h2 : Continuous (fun x : Space × Space => r.bounded n k x.2) :=
    (r.bounded_cont n k).comp continuous_snd
  exact (lift_cont (r.tilt k) r.inv_pos' r.rootEq n).comp
    (((r.powerJ_cont n).comp (h1.add h2)).sub ((r.powerJ_cont n).comp h1))

theorem truncated_limit (n : ℕ) {I : Type*} {l : Filter I} {k : I → ℕ}
    (hk : Tendsto k l atTop) {x : I → Space × Space} {x₀ : Space × Space}
    (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => r.truncated n (k i) (x i)) l (𝓝 (r.amplitude n x₀)) := by
  have h1 := r.bounded_limit n hk ((continuous_fst.tendsto x₀).comp hx)
  have h2 := r.bounded_limit n hk ((continuous_snd.tendsto x₀).comp hx)
  exact moving_lift r.tilt _ r.tilt_pt r.inv_pos' r.rootEq ENNReal.ofReal_ne_top hk
    ((((r.powerJ_cont n).tendsto _).comp (h1.add h2)).sub
      (((r.powerJ_cont n).tendsto _).comp h1))

/-- Original triangular coefficient, with the separate truncations,
spatial cutoff and the additive 1/k in the power difference. -/
def actual (k : ℕ) (y u v : ℝ) : ℝ :=
  let a := min (max u 0) (k:ℝ)
  let b := min (max v 0) (k:ℝ)
  if |y| ≤ k then ((a+b)^r.j-a^r.j+1/(k:ℝ))^r.α⁻¹ - (1/(k:ℝ))^r.α⁻¹ else 0

theorem truncated_ae (n k : ℕ) (x : Space × Space) :
    ⇑(r.truncated n k x) =ᵐ[Clock.spaceTime n] fun z =>
      r.actual k z.2 (value (read x.1) z) (value (read x.2) z) := by
  let u := r.bounded n k x.1
  let v := r.bounded n k x.2
  let d := r.powerJ n (u+v) - r.powerJ n u
  refine ((r.tilt k).lift_ae r.inv_pos' r.rootEq measurable_snd d).trans ?_
  filter_upwards [Lp.coeFn_sub (r.powerJ n (u+v)) (r.powerJ n u),
    r.powerJ_ae n (u+v),r.powerJ_ae n u,Lp.coeFn_add u v,
    r.bounded_ae n k x.1,r.bounded_ae n k x.2] with z hd hs hu ha hx hy
  change u z = _ at hx
  change v z = _ at hy
  have pu : 0 ≤ u z := by rw [hx]; exact le_min (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
  have pv : 0 ≤ v z := by rw [hy]; exact le_min (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
  have pd : 0 ≤ (u z+v z)^r.j - (u z)^r.j :=
    sub_nonneg.mpr (Real.rpow_le_rpow pu (le_add_of_nonneg_right pv) (zero_le_one.trans r.hj))
  dsimp only [tilt,d]
  rw [G23.Fields.regular_field]
  rw [hd,Pi.sub_apply,hs,hu,ha,Pi.add_apply,max_eq_right (add_nonneg pu pv),
    max_eq_right pu,max_eq_right pd,hx,hy]
  simp only [actual,value,max_eq_left (NNReal.coe_nonneg _),Set.indicator,mem_Icc,abs_le]

end Range
end SHEUnified.Group19.Triangle.Slab
end
