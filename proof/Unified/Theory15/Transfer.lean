import Unified.Theory15.Net
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import SheTheorem.HeatKernel

/-! Transfer from a fine mesh to the actual centre. A Gaussian at fixed
variance does not have a bounded translation ratio on the whole line.
The additive error here can beat any prescribed exponential mass growth. -/
open MeasureTheory Filter Set SheTheorem
open scoped Topology
noncomputable section
namespace Unified.Theory15

variable {d t L M T b : ℝ}

theorem gaussian_shift (hd : 0 < d) (pt : 0 < t) (st : t < 1) (L : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ u v : ℝ, |u-v| ≤ t^j →
      heatKernel d u ≤ 2 * heatKernel d v + heatKernel d 0 * Real.exp (-L*j) := by
  have z := ((tendsto_self_mul_const_pow_of_lt_one pt.le st).const_mul (2*d*L)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one pt.le st).const_mul 2)
  simp only [mul_zero,add_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds (show 0 < 2*d*Real.log 2 by
    exact mul_pos (by positivity) (Real.log_pos (by norm_num))))] with j small
  change 2*d*L*((j:ℝ)*t^j)+2*t^j < 2*d*Real.log 2 at small
  intro u v close
  have base : heatKernel d u = heatKernel d 0 * Real.exp (-(u^2)/(2*d)) := by
    simp [heatKernel,hd]
  rw [base]
  by_cases far : 2*d*L*j ≤ u^2
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (heatKernel_nonneg _ _))
    apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
    rw [Real.exp_le_exp,div_le_iff₀ (by positivity)]
    linarith
  have unit := pow_le_one₀ (n := j) pt.le st.le
  have diff : v^2-u^2 ≤ (u^2+2)*t^j := by
    calc
      _ = (v-u)*(v+u) := by ring
      _ ≤ |(v-u)*(v+u)| := le_abs_self _
      _ = |v+u| * |u-v| := by rw [abs_mul,abs_sub_comm v u,mul_comm]
      _ ≤ _ := by
        refine mul_le_mul ?_ close (abs_nonneg _) (by positivity)
        have h := abs_le.mp close
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u-1),sq_nonneg (u+1),h.1,h.2]
  have bound := diff.trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_of_not_ge far) (le_refl 2)) (by positivity : 0 ≤ t^j))
  have exp : Real.exp (-(u^2)/(2*d)) ≤ 2 * Real.exp (-(v^2)/(2*d)) := by
    calc
      _ ≤ Real.exp (Real.log 2 + -(v^2)/(2*d)) := by
        rw [Real.exp_le_exp, ← sub_le_iff_le_add, ← sub_div,div_le_iff₀ (by positivity)]
        linarith
      _ = _ := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)
  have hv : heatKernel d v = heatKernel d 0 * Real.exp (-(v^2)/(2*d)) := by
    simp [heatKernel,hd]
  rw [hv, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left exp (heatKernel_nonneg _ _)

/-- μ j is the already mass-normalized physical measure, before recentering.
Its mass can grow exponentially. -/
def pairing (μ : ℕ → Measure ℝ) (T b d x : ℝ) (j : ℕ) :=
  ∫ z, heatKernel d ((z-x)/radius T b j) ∂μ j

theorem pairing_close (μ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ht : 0 < T) (hb : 0 < b) (hd : 0 < d) (pt : 0 < t) (st : t < 1)
    (growth : ∀ᶠ j : ℕ in atTop, (μ j).real univ ≤ Real.exp (L*j))
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ x y : ℝ, |y-x| ≤ radius T b j * t^j →
      pairing μ T b d x j ≤ 2 * pairing μ T b d y j + ε := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul (heatKernel d 0)
  rw [mul_zero] at z
  filter_upwards [growth, gaussian_shift hd pt st (L+1), z.eventually (gt_mem_nhds pe)]
    with j mass shift small
  intro x y near
  let f (a z : ℝ) := heatKernel d ((z-a)/radius T b j)
  let e := heatKernel d 0 * Real.exp (-(L+1)*j)
  have i (a) : Integrable (f a) (μ j) := by
    have cont : Continuous (f a) := (continuous_heatKernel hd).comp (show Continuous (fun z : ℝ => (z-a)/radius T b j) by fun_prop)
    refine (integrable_const (heatKernel d 0)).mono' cont.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      unfold f
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hd _
  have cmp : ∀ z, f x z ≤ 2 * f y z + e := by
    intro z
    apply shift
    have pr : 0 < radius T b j := by unfold radius; positivity
    rw [← sub_div,show z-x-(z-y)=y-x by ring,abs_div,abs_of_pos pr,div_le_iff₀ pr,mul_comm]
    exact near
  have h := integral_mono (i x) (((i y).const_mul 2).add (integrable_const e)) cmp
  rw [integral_add' ((i y).const_mul 2) (integrable_const e),integral_const_mul,
    integral_const,smul_eq_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  have ne : 0 ≤ e := mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right mass ne).trans ?_
  unfold e
  rw [mul_left_comm,← Real.exp_add,show L*(j:ℝ) + -(L+1)*j = (j:ℝ)*(-1) by ring,
    Real.exp_natCast_mul]
  exact le_of_lt small

#print axioms gaussian_shift
#print axioms pairing_close

def inside (μ : ℕ → Measure ℝ) (T b M x : ℝ) (j : ℕ) : Prop :=
  M⁻¹ ≤ pairing μ T b 1 x j ∧ pairing μ T b 128 x j ≤ M

theorem move_box (μ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ht : 0 < T) (hb : 0 < b) (pm : 0 < M) (pt : 0 < t) (st : t < 1)
    (growth : ∀ᶠ j : ℕ in atTop, (μ j).real univ ≤ Real.exp (L*j)) :
    ∀ᶠ j : ℕ in atTop, ∀ x y : ℝ, |y-x| ≤ radius T b j * t^j →
      inside μ T b M x j → inside μ T b (4*M) y j := by
  filter_upwards [pairing_close μ ht hb (d := 1) (by norm_num) pt st growth
    (ε := M⁻¹/2) (by positivity), pairing_close μ ht hb (d := 128)
    (by norm_num) pt st growth pm] with j narrow wide
  rintro x y near ⟨lower,upper⟩
  constructor
  · rw [show (4*M)⁻¹ = M⁻¹ / 4 by field_simp]
    linarith [narrow x y near]
  · linarith [wide y x (by rwa [abs_sub_comm])]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {G : Filtration ℕ m} {Γ : Ω → Set ℝ} {V : ℝ → ℕ → Ω → ℝ}
  {a c A C : ℝ}

def marked (μ : Ω → ℕ → Measure ℝ) (T b M x : ℝ) (j : ℕ) :=
  {w | inside (μ w) T b M x j}

/-- Exact-centre returns, simultaneously for every boundary point of the
compact interval. The growth exponent is allowed to be random. -/
theorem exact_returns (μ : Ω → ℕ → Measure ℝ) [∀ w j, IsFiniteMeasure (μ w j)]
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pm : 0 < M) (ac : a ≤ c)
    (growth : ∀ᵐ w ∂P, ∃ L : ℝ, ∀ᶠ j : ℕ in atTop,
      (μ w j).real univ ≤ Real.exp (L*j))
    (z : ZoomBounds P G Γ (marked μ T b M) V a c T b A C) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, ∀ y ∈ Γ w ∩ Icc a c, ∃ j : ℕ,
      n - n/2 ≤ j ∧ j < n ∧ inside (μ w) T b (4*M) y j := by
  obtain ⟨t,pt,st,et⟩ := eighthRoot hb sb
  have sum := lost_summable ac ht hb sb pt st et (mul_nonneg z.nonnegC z.nonnegA)
    (z.failure_le hb)
  filter_upwards [growth,ae_eventually_notMem sum] with w hw good
  obtain ⟨L,hl⟩ := hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp (move_box (μ w) ht hb pm pt st hl)
  filter_upwards [good,eventually_ge_atTop (2*N)] with n hn big
  intro y hy
  have near : ∃ x ∈ centres a c T b t, ∃ j : ℕ, n - n/2 ≤ j ∧ j < n ∧
      w ∈ marked μ T b M x j ∧ |y-x| < radius T b n * t^n := by
    by_contra no
    exact hn ⟨y,hy,no⟩
  obtain ⟨x,_,j,lo,up,box,dist⟩ := near
  refine ⟨j,lo,up,hN j (by omega) x y (dist.le.trans ?_) box⟩
  exact mul_le_mul (radius_anti T hb sb up.le) (pow_le_pow_of_le_one pt.le st.le up.le)
    (by positivity) (by unfold radius; positivity)

#print axioms move_box
#print axioms exact_returns

open scoped NNReal ENNReal
def physical (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (T b k : ℝ) (w : Ω) (j : ℕ) : Measure ℝ :=
  ((T*b^j)^(-k-1/2 : ℝ)).toNNReal • (X (T-T*b^j).toNNReal w : Measure ℝ)

instance physical_finite (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (T b k : ℝ) (w : Ω) (j : ℕ) :
    IsFiniteMeasure (physical X T b k w j) := by unfold physical; infer_instance

/-- Only a first-moment bound for the unscaled total mass is needed.
No sample-path bound or restriction on the sign of the scaling power. -/
theorem physical_growth (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (k : ℝ)
    (ht : 0 < T) (hb : 0 < b) {R : ℝ}
    (budget : ∀ j : ℕ, let f := fun w => (X (T-T*b^j).toNNReal w : Measure ℝ).real univ;
      Integrable f P ∧ (∫ w, f w ∂P) ≤ R) :
    ∀ᵐ w ∂P, ∃ L : ℝ, ∀ᶠ j : ℕ in atTop,
      (physical X T b k w j).real univ ≤ Real.exp (L*j) := by
  let p := -k-1/2
  let f (j : ℕ) (w : Ω) := (X (T-T*b^j).toNNReal w : Measure ℝ).real univ
  let E (j : ℕ) := {w | (2:ℝ)^j ≤ T^p * f j w}
  have bd (j : ℕ) : P.real (E j) ≤ T^p * R * (1/2:ℝ)^j := by
    obtain ⟨i,h⟩ := budget j
    have m := mul_meas_ge_le_integral_of_nonneg (f := fun w => T^p * f j w)
      (ae_of_all P (fun w => show 0 ≤ T^p * f j w from
        mul_nonneg (by positivity) measureReal_nonneg))
      (show Integrable (fun w => T^p * f j w) P from i.const_mul _) ((2:ℝ)^j)
    rw [integral_const_mul] at m
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity),mul_comm]
    exact m.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have sum : Summable (fun j => P.real (E j)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) bd
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
  have fin : (∑' j, P (E j)) ≠ ∞ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using
      sum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with w hw
  refine ⟨Real.log (2*b^p),?_⟩
  filter_upwards [hw] with j hj
  have small : T^p * f j w ≤ 2^j := (not_le.mp (show ¬ (2:ℝ)^j ≤ T^p * f j w from hj)).le
  change (((T*b^j)^p).toNNReal • (X (T-T*b^j).toNNReal w : Measure ℝ)).real univ ≤ _
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (by positivity),
    Real.mul_rpow ht.le (by positivity), ← Real.rpow_natCast_mul hb.le,
    mul_comm (j:ℝ) p, Real.rpow_mul_natCast hb.le, mul_comm (Real.log _),
    Real.exp_natCast_mul, Real.exp_log (by positivity), mul_pow]
  calc
    _ = T^p * f j w * (b^p)^j := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)

#print axioms physical_growth


/-- In physical units all boundary points return at their own centres.
The deterministic initial mass only enters via the budget R.
Each application fixes a single T; no common null set over T is claimed. -/
theorem physical_returns (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (k : ℝ)
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pm : 0 < M) {R : ℝ}
    (budget : ∀ j : ℕ, let f := fun w => (X (T-T*b^j).toNNReal w : Measure ℝ).real univ;
      Integrable f P ∧ (∫ w, f w ∂P) ≤ R)
    (z : ∀ N : ℕ, ∃ A C, ZoomBounds P G Γ (marked (physical X T b k) T b M)
      V (-(N:ℝ)) N T b A C) :
    ∀ᵐ w ∂P, ∀ y ∈ Γ w, ∃ᶠ j in atTop,
      inside (physical X T b k w) T b (4*M) y j := by
  choose A C h using z
  have ret (N : ℕ) := exact_returns (physical X T b k) ht hb sb pm
    (show -(N:ℝ) ≤ N by linarith [(Nat.cast_nonneg (α := ℝ) N)])
    (physical_growth X k ht hb budget) (h N)
  filter_upwards [ae_all_iff.mpr ret] with w hw
  intro y hy
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  apply frequently_atTop.mpr
  intro i
  obtain ⟨n,hn,hi⟩ := ((hw N).and (eventually_ge_atTop (2*i))).exists
  obtain ⟨j,lo,_,box⟩ := hn y ⟨hy,Ioo_subset_Icc_self (abs_lt.mp hN)⟩
  exact ⟨j,by omega,box⟩

#print axioms physical_returns
end Unified.Theory15
