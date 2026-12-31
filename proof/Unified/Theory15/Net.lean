import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A finer mesh than the hitting radius gives simultaneous returns at
vanishing relative distance from *every* boundary point. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Unified.Theory15

def radius (T b : ℝ) (n : ℕ) := Real.sqrt T * Real.sqrt b ^ n

theorem radius_eq {T b : ℝ} (ht : 0 < T) (hb : 0 < b) (n : ℕ) :
    radius T b n = Real.sqrt (T * b ^ n) := by
  rw [radius, Real.sqrt_mul ht.le]
  congr 1
  conv_rhs => rw [← Real.sq_sqrt hb.le, ← pow_mul, Nat.mul_comm, pow_mul,
    Real.sqrt_sq (by positivity)]

def point (a c r : ℝ) (i : ℕ) := min c (a + (i : ℝ) * r)

theorem mesh {a c r : ℝ} (ac : a ≤ c) (hr : 0 < r) :
    ∃ N : ℕ, (N : ℝ) * r ≤ c - a + r ∧
      (∀ i, point a c r i ∈ Icc a c) ∧
      ∀ y ∈ Icc a c, ∃ i ∈ Finset.range N, |y - point a c r i| < r := by
  refine ⟨⌊(c-a)/r⌋₊ + 1, ?_, fun i => ?_, fun y hy => ?_⟩
  · have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ac) hr.le))
    push_cast
    linarith
  · exact ⟨le_min ac (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  · let i := ⌊(y-a)/r⌋₊
    have hi : i ≤ ⌊(c-a)/r⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 a) hr.le)
    have l : (i : ℝ) * r ≤ y-a :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hr.le))
    have u : y-a < ((i : ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
    rw [point, min_eq_right (by linarith [hy.2] : a + (i:ℝ)*r ≤ c), abs_lt]
    constructor <;> linarith

/-- The parity loss in the exact window is bounded by one factor of the drift.
Taking t = b^(1/8) pays for a mesh finer than the radius by t^n. -/
theorem parityCost {b t q : ℝ} (hb : 0 < b) (sb : b < 1)
    (ht : 0 < t) (hq : 0 < q) (et : (t*q)^2 = Real.sqrt b) (n : ℕ) :
    (b * Real.sqrt b) ^ (n / 2) * (b * Real.sqrt b) ≤
      (Real.sqrt b) ^ n * t ^ n * q ^ n := by
  have eb : b = (t*q)^4 := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, et, Real.sq_sqrt hb.le]
  have st : t*q ≤ 1 := by
    by_contra! h
    exact (not_lt.mpr (one_le_pow₀ h.le (n := 4))) (eb ▸ sb)
  rw [mul_assoc ((Real.sqrt b)^n), ← mul_pow, et.symm, eb, ← pow_add, ← pow_succ, ← pow_mul, ← pow_mul,
    ← pow_add]
  exact pow_le_pow_of_le_one (mul_pos ht hq).le st (by omega)

theorem meshCost {a c T b t q C : ℝ} {N n : ℕ}
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pt : 0 < t) (st : t ≤ 1) (pq : 0 < q)
    (et : (t*q)^2 = Real.sqrt b) (hc : 0 ≤ C)
    (size : (N : ℝ) * (radius T b n * t^n) ≤ c-a + radius T b n * t^n) :
    (N : ℝ) * (C * (b * Real.sqrt b)^(n/2)) ≤
      ((c-a+Real.sqrt T)*C / (Real.sqrt T * (b * Real.sqrt b))) * q^n := by
  have sr : Real.sqrt b ≤ 1 := ((Real.sqrt_lt hb.le zero_le_one).mpr (by simpa using sb)).le
  have bound : (N : ℝ) * (radius T b n * t^n) ≤ c-a + Real.sqrt T :=
    size.trans (add_le_add le_rfl (le_trans
      (mul_le_of_le_one_right (by unfold radius; positivity) (pow_le_one₀ pt.le st))
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (Real.sqrt_nonneg _) sr))))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = ((N:ℝ) * C * Real.sqrt T) *
          ((b * Real.sqrt b)^(n/2) * (b * Real.sqrt b)) := by ring
    _ ≤ ((N:ℝ) * C * Real.sqrt T) * ((Real.sqrt b)^n * t^n * q^n) :=
      mul_le_mul_of_nonneg_left (parityCost hb sb pt pq et n) (by positivity)
    _ = (N:ℝ) * (radius T b n * t^n) * C * q^n := by unfold radius; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound hc) (by positivity)


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {Γ : Ω → Set ℝ} {K : ℝ → ℕ → Set Ω} {a c T b t C : ℝ}

/-- Failure at a single deterministic centre. The window stops strictly
before n, and has exactly floor(n/2) steps, including at odd n. -/
def failure (Γ : Ω → Set ℝ) (K : ℝ → ℕ → Set Ω) (T b x : ℝ) (n : ℕ) :=
  {w | (Γ w ∩ Ioo (x - radius T b n) (x + radius T b n)).Nonempty ∧
    ∀ j, n - n/2 ≤ j → j < n → w ∉ K x j}

def centres (a c T b t : ℝ) : Set ℝ :=
  Set.range fun p : ℕ × ℕ => point a c (radius T b p.1 * t^p.1) p.2

/-- The centre may depend on y and n, but the dictionary does not depend on ω. -/
def lost (Γ : Ω → Set ℝ) (K : ℝ → ℕ → Set Ω) (a c T b t : ℝ) (n : ℕ) :=
  {w | ∃ y ∈ Γ w ∩ Icc a c, ¬ ∃ x ∈ centres a c T b t, ∃ j : ℕ,
    n - n/2 ≤ j ∧ j < n ∧ w ∈ K x j ∧ |y-x| < radius T b n * t^n}

theorem mesh_tradeoff {q : ℝ} (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (pt : 0 < t) (st : t ≤ 1) (pq : 0 < q) (et : (t*q)^2 = Real.sqrt b) (hc : 0 ≤ C)
    (n : ℕ) (one : ∀ x ∈ Icc a c, P.real (failure Γ K T b x n) ≤
      C * (b * Real.sqrt b)^(n/2)) :
    P.real (lost Γ K a c T b t n) ≤
      ((c-a+Real.sqrt T)*C / (Real.sqrt T * (b * Real.sqrt b))) * q^n := by
  let r := radius T b n * t^n
  have pr : 0 < r := by unfold r radius; positivity
  have small : r ≤ radius T b n :=
    mul_le_of_le_one_right (by unfold radius; positivity) (pow_le_one₀ pt.le st)
  obtain ⟨N,size,mem,cov⟩ := mesh ac pr
  let E (i : ℕ) := failure Γ K T b (point a c r i) n
  have sub : lost Γ K a c T b t n ⊆ ⋃ i ∈ Finset.range N, E i := by
    rintro w ⟨y, ⟨hy,iy⟩, bad⟩
    obtain ⟨i,hi,near⟩ := cov y iy
    obtain ⟨hl,hu⟩ := abs_lt.mp (near.trans_le small)
    refine mem_iUnion₂.mpr ⟨i,hi,⟨y,hy,?_,?_⟩,?_⟩
    · linarith
    · linarith
    · intro j lo up box
      exact bad ⟨_,⟨(n,i),rfl⟩,j,lo,up,box,near⟩
  have count := Finset.sum_le_card_nsmul (Finset.range N) (fun i => P.real (E i))
    (C * (b * Real.sqrt b)^(n/2)) (fun i _ => one _ (mem i))
  rw [nsmul_eq_mul, Finset.card_range] at count
  exact (measureReal_mono sub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ E).trans
      (count.trans (meshCost ht hb sb pt st pq et hc size)))

theorem lost_bound (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (pt : 0 < t) (st : t < 1) (et : t^4 = Real.sqrt b) (hc : 0 ≤ C)
    (n : ℕ) (one : ∀ x ∈ Icc a c, P.real (failure Γ K T b x n) ≤
      C * (b * Real.sqrt b)^(n/2)) :
    P.real (lost Γ K a c T b t n) ≤
      ((c-a+Real.sqrt T)*C / (Real.sqrt T * (b * Real.sqrt b))) * t^n := by
  exact mesh_tradeoff ac ht hb sb pt st.le pt (by rw [← sq t, ← pow_mul]; exact et) hc n one

/-- Original mesh and rate b^(n/4), including the odd levels. -/
theorem original_bound (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (hc : 0 ≤ C) (n : ℕ)
    (one : ∀ x ∈ Icc a c, P.real (failure Γ K T b x n) ≤ C * (b * Real.sqrt b)^(n/2)) :
    P.real (lost Γ K a c T b 1 n) ≤
      ((c-a+Real.sqrt T)*C / (Real.sqrt T * (b * Real.sqrt b))) *
        Real.sqrt (Real.sqrt b)^n :=
  mesh_tradeoff (t := 1) (q := Real.sqrt (Real.sqrt b)) ac ht hb sb zero_lt_one le_rfl (by positivity)
    (by rw [one_mul,Real.sq_sqrt (Real.sqrt_nonneg _)]) hc n one

theorem original_summable (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (hc : 0 ≤ C)
    (one : ∀ n, ∀ x ∈ Icc a c, P.real (failure Γ K T b x n) ≤
      C * (b * Real.sqrt b)^(n/2)) :
    (∑' n, P (lost Γ K a c T b 1 n)) ≠ ∞ := by
  have sr : Real.sqrt b < 1 := (Real.sqrt_lt hb.le zero_le_one).mpr (by simpa using sb)
  have sr' : Real.sqrt (Real.sqrt b) < 1 :=
    (Real.sqrt_lt (Real.sqrt_nonneg b) zero_le_one).mpr (by simpa using sr)
  have h : Summable (fun n => P.real (lost Γ K a c T b 1 n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun n => original_bound ac ht hb sb hc n (one n))
      ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) sr').mul_left _)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using
    h.tsum_ofReal_ne_top

#print axioms original_summable

theorem lost_summable (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (pt : 0 < t) (st : t < 1) (et : t^4 = Real.sqrt b) (hc : 0 ≤ C)
    (one : ∀ n, ∀ x ∈ Icc a c, P.real (failure Γ K T b x n) ≤
      C * (b * Real.sqrt b)^(n/2)) :
    (∑' n, P (lost Γ K a c T b t n)) ≠ ∞ := by
  have h : Summable (fun n => P.real (lost Γ K a c T b t n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun n => lost_bound ac ht hb sb pt st et hc n (one n))
      ((summable_geometric_of_lt_one pt.le st).mul_left _)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using
    h.tsum_ofReal_ne_top

theorem eighthRoot (hb : 0 < b) (sb : b < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t^4 = Real.sqrt b := by
  have step (x : ℝ) (p : 0 < x) (h : x < 1) : Real.sqrt x < 1 :=
    (Real.sqrt_lt p.le zero_le_one).mpr (by simpa using h)
  refine ⟨Real.sqrt (Real.sqrt (Real.sqrt b)), by positivity,
    step _ (by positivity) (step _ (by positivity) (step _ hb sb)), ?_⟩
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem radius_anti (T : ℝ) (hb : 0 < b) (sb : b < 1) :
    Antitone (radius T b) := by
  intro n m h
  have sr := (Real.sqrt_lt hb.le zero_le_one).mpr (by simpa using sb)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (Real.sqrt_nonneg _) sr.le h) (Real.sqrt_nonneg _)

theorem radius_zero (T : ℝ) (hb : 0 < b) (sb : b < 1) :
    Tendsto (radius T b) atTop (𝓝 0) := by
  have sr := (Real.sqrt_lt hb.le zero_le_one).mpr (by simpa using sb)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg b) sr).const_mul (Real.sqrt T)
  rw [mul_zero] at h
  exact h

/-- One exceptional set works for the whole compact interval, all sufficiently
fine windows and all positive relative accuracies. A singleton is allowed. -/
theorem simultaneous (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (hc : 0 ≤ C) (one : ∀ n, ∀ x ∈ Icc a c, P.real (failure Γ K T b x n) ≤
      C * (b * Real.sqrt b)^(n/2)) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧
      ∀ᵐ w ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ y ∈ Γ w ∩ Icc a c, ∃ x ∈ D, ∃ j : ℕ,
          n - n/2 ≤ j ∧ j < n ∧ w ∈ K x j ∧ |y-x| < ε * radius T b j := by
  obtain ⟨t,pt,st,et⟩ := eighthRoot hb sb
  refine ⟨centres a c T b t, countable_range _, ?_, ?_⟩
  · rintro _ ⟨⟨n,i⟩,rfl⟩
    exact ⟨le_min ac (le_add_of_nonneg_right (by dsimp [radius]; positivity)), min_le_left _ _⟩
  · filter_upwards [ae_eventually_notMem (lost_summable ac ht hb sb pt st et hc one)]
      with w good
    intro ε pe
    filter_upwards [good, (tendsto_pow_atTop_nhds_zero_of_lt_one pt.le st).eventually
      (gt_mem_nhds pe)] with n hn small
    intro y hy
    obtain ⟨x,dx,j,lo,up,box,dist⟩ := not_not.mp (fun no => hn ⟨y,hy,no⟩ :
      ¬ ¬ ∃ x ∈ centres a c T b t, ∃ j : ℕ, n - n/2 ≤ j ∧ j < n ∧
        w ∈ K x j ∧ |y-x| < radius T b n * t^n)
    refine ⟨x,dx,j,lo,up,box,dist.trans_le ?_⟩
    rw [mul_comm ε]
    exact mul_le_mul (radius_anti T hb sb up.le) (le_of_lt small) (by positivity)
      (by unfold radius; positivity)

#print axioms lost_bound
#print axioms simultaneous

end Unified.Theory15
end

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Unified.Theory15
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {G : Filtration ℕ m} {q A C T b a c : ℝ}

/-- Backwards estimate with an arbitrary past test. Only the one-step
hypotheses are used, even when the terminal hit is only completion measurable. -/
theorem past_test {V : ℕ → Ω → ℝ} {B : ℕ → Set Ω} {E : Set Ω}
    (hq : 0 ≤ q) (hc : 0 ≤ C)
    (adapt : ∀ j, MeasurableSet[G j] (B j))
    (iv : ∀ j, Integrable (V j) P) (pos : ∀ j, 0 ≤ᵐ[P] V j)
    (drift : ∀ j, ∀ᵐ w ∂P, w ∉ B j → P[V (j+1) | G j] w ≤ q * V j w)
    {n : ℕ} (me : NullMeasurableSet E P)
    (hit : ∀ᵐ w ∂P, P[E.indicator (fun _ => (1:ℝ)) | G n] w ≤ C * V n w)
    (d k : ℕ) (endpt : k+d=n) {S : Set Ω} (ms : MeasurableSet[G k] S) :
    P.real {w | w ∈ E ∧ w ∈ S ∧ ∀ j, k ≤ j → j < n → w ∉ B j} ≤
      C * q^d * ∫ w in S, V k w ∂P := by
  induction d generalizing k S with
  | zero =>
    have e : k = n := by omega
    subst k
    have i : Integrable (E.indicator (fun _ => (1:ℝ))) P :=
      (integrable_const _).indicator₀ me
    refine le_trans (measureReal_mono (s₂ := E ∩ S) ?_ (measure_ne_top P _)) ?_
    · exact fun w hw => ⟨hw.1,hw.2.1⟩
    have null : NullMeasurableSet E (P.restrict S) := me.mono_ac Measure.absolutelyContinuous_restrict
    rw [pow_zero,mul_one,← measureReal_restrict_apply₀ null,
      ← setIntegral_one_eq_measureReal,← integral_indicator₀ null,
      ← setIntegral_condExp (G.le n) i ms,← integral_const_mul]
    exact integral_mono_ae integrable_condExp.integrableOn
      ((iv n).const_mul C).integrableOn (ae_restrict_of_ae hit)
  | succ d ih =>
    let R := S ∩ (B k)ᶜ
    have mr : MeasurableSet[G k] R := ms.inter (adapt k).compl
    have tail := ih (k+1) (by omega) (G.mono (Nat.le_succ k) _ mr)
    have first : (∫ w in R, V (k+1) w ∂P) ≤ q * ∫ w in S, V k w ∂P := by
      rw [← setIntegral_condExp (G.le k) (iv _) mr]
      have cut : (∫ w in R, V k w ∂P) ≤ ∫ w in S, V k w ∂P :=
        setIntegral_mono_set (iv k).integrableOn (ae_restrict_of_ae (pos k))
          (ae_of_all _ (fun _ h => h.1))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left cut hq)
      rw [← integral_const_mul]
      apply integral_mono_ae integrable_condExp.integrableOn ((iv k).const_mul q).integrableOn
      filter_upwards [ae_restrict_mem (G.le _ _ mr), ae_restrict_of_ae (drift k)] with w hw hd
      exact hd hw.2
    rw [pow_succ, ← mul_assoc C, mul_assoc (C * q^d)]
    refine le_trans ?_ (tail.trans (mul_le_mul_of_nonneg_left first (by positivity)))
    apply measureReal_mono _ (measure_ne_top P _)
    rintro w ⟨he,hs,avoid⟩
    exact ⟨he,⟨hs,avoid k le_rfl (by omega)⟩,fun j hj => avoid j (by omega)⟩

variable {Γ : Ω → Set ℝ} {K : ℝ → ℕ → Set Ω}

/-- One-centre data at the filtration cuts T - T b^j. The only uniform
expectation bound needed is for centres inside this compact interval. -/
structure ZoomBounds (P : Measure Ω) (G : Filtration ℕ m)
    (Γ : Ω → Set ℝ) (K : ℝ → ℕ → Set Ω) (V : ℝ → ℕ → Ω → ℝ)
    (a c T b A C : ℝ) : Prop where
  nonnegA : 0 ≤ A
  nonnegC : 0 ≤ C
  box : ∀ x ∈ Icc a c, ∀ j, MeasurableSet[G j] (K x j)
  integrable : ∀ x ∈ Icc a c, ∀ j, Integrable (V x j) P
  nonneg : ∀ x ∈ Icc a c, ∀ j, 0 ≤ᵐ[P] V x j
  mean : ∀ x ∈ Icc a c, ∀ j, (∫ w, V x j w ∂P) ≤ A
  drift : ∀ x ∈ Icc a c, ∀ j, ∀ᵐ w ∂P, w ∉ K x j →
    P[V x (j+1) | G j] w ≤ (b * Real.sqrt b) * V x j w
  hit : ∀ x ∈ Icc a c, ∀ n,
    let E := {w | (Γ w ∩ Ioo (x - radius T b n) (x + radius T b n)).Nonempty}
    NullMeasurableSet E P ∧
    ∀ᵐ w ∂P, P[E.indicator (fun _ => (1:ℝ)) | G n] w ≤ C * V x n w

variable {V : ℝ → ℕ → Ω → ℝ}

theorem ZoomBounds.failure_le (z : ZoomBounds P G Γ K V a c T b A C)
    (hb : 0 < b) (n : ℕ) (x : ℝ) (hx : x ∈ Icc a c) :
    P.real (failure Γ K T b x n) ≤ C * A * (b * Real.sqrt b)^(n/2) := by
  obtain ⟨me,h⟩ := z.hit x hx n
  have hq : 0 ≤ b * Real.sqrt b := by positivity
  have hc := z.nonnegC
  have aux := past_test hq hc (z.box x hx) (z.integrable x hx) (z.nonneg x hx)
    (z.drift x hx) me h (n/2) (n-n/2) (by omega) (S := univ) MeasurableSet.univ
  simp only [mem_univ, true_and, setIntegral_univ] at aux
  exact aux.trans ((mul_le_mul_of_nonneg_left (z.mean x hx _) (by positivity)).trans_eq (by ring))

theorem ZoomBounds.return_windows (z : ZoomBounds P G Γ K V a c T b A C)
    (ac : a ≤ c) (ht : 0 < T) (hb : 0 < b) (sb : b < 1) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧
      ∀ᵐ w ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ y ∈ Γ w ∩ Icc a c, ∃ x ∈ D, ∃ j : ℕ,
          n - n/2 ≤ j ∧ j < n ∧ w ∈ K x j ∧ |y-x| < ε * radius T b j :=
  simultaneous ac ht hb sb (mul_nonneg z.nonnegC z.nonnegA) (z.failure_le hb)

#print axioms past_test
#print axioms ZoomBounds.return_windows
end Unified.Theory15
