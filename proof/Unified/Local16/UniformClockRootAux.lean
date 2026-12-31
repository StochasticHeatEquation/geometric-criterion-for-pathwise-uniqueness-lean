import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Reuse the proofs in Joint.Power, Actual.StripHolder, Local16.Sublinear,
   Stopped14 and First14 under local names. This avoids importing the entire
   strip approximation project for three deterministic inequalities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Unified.Local16.RootAux


variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem power_mean (ν : Measure E) {p : ℝ} (hp : 1 ≤ p)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) ≤ (∫⁻ x, f x ^ p ∂ν) ^ (1/p : ℝ) * (ν univ) ^ (1-1/p : ℝ) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp
  have hh := Real.HolderConjugate.conjExponent h
  have he : 1/p.conjExponent = 1 - 1/p := by
    simp only [one_div]
    linarith [(Real.holderConjugate_iff.mp hh).2]
  simpa [he] using ENNReal.lintegral_mul_le_Lp_mul_Lq ν hh hf.aemeasurable
    (measurable_const (a:=(1 : ℝ≥0∞))).aemeasurable

variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem prob_power {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ^ a ∂P) ≤ (∫⁻ ω, f ω ∂P)^a := by
  have h := power_mean P (one_le_div ha |>.mpr ha') (hf.pow_const a)
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one,
    one_div,inv_inv,measure_univ,ENNReal.one_rpow,mul_one] using h

structure Admissible (a γ : ℝ) : Prop where
  lower : 1 < a
  upper : a ≤ 2
  power : 1/a ≤ γ
  sub : γ < 1

variable {a γ : ℝ}

theorem Admissible.pos (h : Admissible a γ) : 0 < γ :=
  (one_div_pos.mpr (zero_lt_one.trans h.lower)).trans_le h.power

theorem Admissible.low (h : Admissible a γ) : 1 ≤ γ*a :=
  (div_le_iff₀ (zero_lt_one.trans h.lower)).mp h.power

theorem Admissible.high (h : Admissible a γ) : γ*a ≤ 2 :=
  (mul_le_of_le_one_left (zero_lt_one.trans h.lower).le h.sub.le).trans h.upper


theorem product_powers (P : Measure Ω) {x y : Ω → ℝ≥0∞} (hx : Measurable x) (hy : Measurable y)
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (he : p + q = 1) :
    (∫⁻ z, x z ^ p * y z ^ q ∂P) ≤ (∫⁻ z, x z ∂P)^p * (∫⁻ z, y z ∂P)^q := by
  rcases hq.eq_or_lt with hq|hq
  · subst q
    simp at he
    simp [he]
  have hh : (p⁻¹).HolderConjugate q⁻¹ := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ hp).mpr (by linarith),by simpa using he⟩
  simpa only [Pi.mul_apply,← ENNReal.rpow_mul,mul_inv_cancel₀ hp.ne',mul_inv_cancel₀ hq.ne',
    ENNReal.rpow_one,one_div,inv_inv] using ENNReal.lintegral_mul_le_Lp_mul_Lq P hh
      (hx.pow_const p).aemeasurable (hy.pow_const q).aemeasurable

theorem prob_powers {x y : Ω → ℝ≥0∞} (hx : Measurable x) (hy : Measurable y)
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (he : p + q ≤ 1) :
    (∫⁻ z, x z ^ p * y z ^ q ∂P) ≤ (∫⁻ z, x z ∂P)^p * (∫⁻ z, y z ∂P)^q := by
  have hr : 0 < 1-q := by linarith
  have hh := product_powers P (hx.pow_const (p/(1-q))) hy hr hq (by ring)
  simp only [← ENNReal.rpow_mul,div_mul_cancel₀ p hr.ne'] at hh
  refine hh.trans (mul_le_mul_left ?_ _)
  have hu := ENNReal.rpow_le_rpow (prob_power (P:=P) (div_pos hp hr)
    ((div_le_one hr).mpr (by linarith)) hx) hr.le
  rwa [← ENNReal.rpow_mul,div_mul_cancel₀ p hr.ne'] at hu

def expL (a γ : ℝ) := (2-a*γ)/a
def expH (a γ : ℝ) := 2*(a*γ-1)/a

theorem exponents (h : Admissible a γ) :
    0 < expL a γ ∧ 0 ≤ expH a γ ∧ expL a γ + expH a γ = γ ∧ expH a γ < 1 := by
  have ha := zero_lt_one.trans h.lower
  have hp : 0 < 2-a*γ := sub_pos.mpr ((mul_lt_of_lt_one_right ha h.sub).trans_le h.upper)
  have hq : 0 ≤ a*γ-1 := sub_nonneg.mpr (by rw [mul_comm]; exact h.low)
  have he : expL a γ + expH a γ = γ := by unfold expL expH; field_simp; ring
  have hl := div_pos hp ha
  exact ⟨hl,div_nonneg (by positivity) ha.le,he,by linarith [show 0 < expL a γ from hl,h.sub]⟩

namespace Single
variable {γ : ℝ}

def allowance (C : ℝ≥0∞) (γ : ℝ) := C * (C ^ (1 / (1 - γ) : ℝ)) ^ γ

theorem allowance_finite {C : ℝ≥0∞} (hc : C ≠ ∞) (hγ : 0 ≤ γ) (hg : γ < 1) :
    allowance C γ ≠ ∞ := ENNReal.mul_ne_top hc (ENNReal.rpow_ne_top_of_nonneg hγ
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr (sub_pos.mpr hg)).le hc))

theorem sublinear (C x : ℝ≥0∞) (hγ : 0 ≤ γ) (hg : γ < 1) :
    C * x ^ γ ≤ allowance C γ + x := by
  have hp := sub_pos.mpr hg
  rcases le_total x (C ^ (1 / (1 - γ) : ℝ)) with h|h
  · exact (mul_le_mul_right (ENNReal.rpow_le_rpow h hγ) C).trans le_self_add
  have hle := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one] at hle
  refine (mul_le_mul_left hle _).trans ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le hγ,sub_add_cancel,ENNReal.rpow_one]
  exact le_add_self

end Single

variable {Z : Type*} [MeasurableSpace Z]
    {A D C m X Y : ℝ≥0∞}

theorem cap (ν : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ≥0∞) (τ : ℝ)
    (before : ∀ r : ℝ, r < τ → (∫⁻ z in {z : ℝ × ℝ | z.1 < r}, f z ∂ν) ≤ m) :
    (∫⁻ z in {z : ℝ × ℝ | z.1 < τ}, f z ∂ν) ≤ m := by
  let S := fun q : ℚ => {z : ℝ × ℝ | z.1 < (q:ℝ) ∧ (q:ℝ) < τ}
  have allS : {z : ℝ × ℝ | z.1 < τ} = ⋃ q, S q := by
    ext z
    simp only [S,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun hz => exists_rat_btwn hz,fun ⟨_,h1,h2⟩ => h1.trans h2⟩
  have hd : Directed (· ⊆ ·) S := by
    intro i j
    by_cases hi : (i:ℝ) < τ
    · by_cases hj : (j:ℝ) < τ
      · rcases le_total (i:ℝ) (j:ℝ) with h|h
        · exact ⟨j,fun z hz => ⟨hz.1.trans_le h,hj⟩,Subset.rfl⟩
        · exact ⟨i,Subset.rfl,fun z hz => ⟨hz.1.trans_le h,hi⟩⟩
      · exact ⟨i,Subset.rfl,fun _ hz => (hj hz.2).elim⟩
    · exact ⟨j,fun _ hz => (hi hz.2).elim,Subset.rfl⟩
  rw [allS,setLIntegral_iUnion_of_directed _ hd]
  apply iSup_le
  intro q
  by_cases hq : (q:ℝ) < τ
  · exact (lintegral_mono_set (show S q ⊆ {z | z.1 < (q:ℝ)} from fun _ hz => hz.1)).trans
      (before _ hq)
  · simp [S,hq]

theorem interpolate (h : Admissible a γ) (ν : Measure Z) (S : Set Z)
    {u b : Z → ℝ≥0∞} (hu : Measurable u)
    (hb : ∀ᵐ z ∂ν.restrict S, b z ≤ u z ^ γ)
    (hU : (∫⁻ z in S, u z ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) ≤ X) :
    (∫⁻ z in S, b z ^ a ∂ν) ^ (1/a:ℝ) ≤
      (∫⁻ z, u z ∂ν) ^ expL a γ * X ^ expH a γ := by
  have ha := zero_lt_one.trans h.lower
  have hl : 0 < 2-a*γ := sub_pos.mpr ((mul_lt_of_lt_one_right ha h.sub).trans_le h.upper)
  have hh : 0 ≤ a*γ-1 := sub_nonneg.mpr (by rw [mul_comm]; exact h.low)
  have hs := product_powers (ν.restrict S) hu (hu.pow_const (2:ℝ)) hl hh (by ring)
  have hi : (∫⁻ z in S, b z ^ a ∂ν) ≤
      (∫⁻ z, u z ∂ν)^(2-a*γ) * (∫⁻ z in S, u z ^ (2:ℝ) ∂ν)^(a*γ-1) := by
    refine le_trans ?_ (hs.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
      (lintegral_mono' Measure.restrict_le_self le_rfl) hl.le) _))
    apply lintegral_mono_ae
    filter_upwards [hb] with z hz
    refine (ENNReal.rpow_le_rpow hz ha.le).trans_eq ?_
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ hl.le (mul_nonneg (by norm_num) hh)]
    ring_nf
  refine (ENNReal.rpow_le_rpow hi (by positivity : 0 ≤ 1/a)).trans ?_
  refine le_trans ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow hU (exponents h).2.1) _)
  apply le_of_eq
  unfold expL expH
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  ring_nf

def allowance (a γ : ℝ) (A C D : ℝ≥0∞) :=
  2*D + Single.allowance (2*(C*A^expL a γ)) (expH a γ)
def budget (a γ : ℝ) (A C D : ℝ≥0∞) :=
  allowance a γ A C D + A^expL a γ * allowance a γ A C D ^ expH a γ

theorem budget_finite (h : Admissible a γ) (ha : A ≠ ∞) (hc : C ≠ ∞) (hd : D ≠ ∞) :
    budget a γ A C D ≠ ∞ := by
  obtain ⟨hl,hh,_,hh'⟩ := exponents h
  have he := ENNReal.rpow_ne_top_of_nonneg hl.le ha
  have hi : allowance a γ A C D ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) hd, Single.allowance_finite
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hc he)) hh hh'⟩
  exact ENNReal.add_ne_top.mpr ⟨hi,ENNReal.mul_ne_top he (ENNReal.rpow_ne_top_of_nonneg hh hi)⟩

theorem close (h : Admissible a γ) (_ha : A ≠ ∞) (_hc : C ≠ ∞) (hx : X ≠ ∞)
    (hu : X ≤ D + C*Y) (hb : Y ≤ A ^ expL a γ * X ^ expH a γ) :
    X + Y ≤ budget a γ A C D := by
  obtain ⟨hl,hh,_,hh'⟩ := exponents h
  have fit : X ≤ allowance a γ A C D := by
    apply ENNReal.le_of_add_le_add_left hx
    rw [← two_mul]
    refine (mul_le_mul_right (hu.trans (add_le_add le_rfl (mul_le_mul_right hb _))) 2).trans ?_
    rw [mul_add,← mul_assoc C,← mul_assoc 2 (C * A ^ expL a γ)]
    refine (add_le_add le_rfl (Single.sublinear _ X hh hh')).trans_eq ?_
    unfold allowance
    ac_rfl
  exact add_le_add fit (hb.trans (mul_le_mul_right (ENNReal.rpow_le_rpow fit hh) _))


end Unified.Local16.RootAux

namespace Unified.Local16.RootAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {T : ℝ≥0} {m : ℝ≥0∞} {A : ℝ≥0 → ℝ≥0∞}

def hitSet (T : ℝ≥0) (A : ℝ≥0 → ℝ≥0∞) (m : ℝ≥0∞) :=
  {t : ℝ≥0 | t = T ∨ (t ≤ T ∧ m ≤ A t)}

def first (T : ℝ≥0) (A : ℝ≥0 → ℝ≥0∞) (m : ℝ≥0∞) := sInf (hitSet T A m)

theorem first_le : first T A m ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl : T ∈ hitSet T A m)

theorem first_before {r : ℝ≥0} (hr : r < first T A m) : A r < m := by
  by_contra! h
  have hmem : r ∈ hitSet T A m := Or.inr ⟨hr.le.trans first_le,h⟩
  exact hr.not_ge (csInf_le (OrderBot.bddBelow _) hmem)

theorem first_lt (ha : Monotone A) (t : ℝ≥0) :
    first T A m < t ↔ T < t ∨ ∃ q : ℚ, (q:ℝ).toNNReal < t ∧ m ≤ A (q:ℝ).toNNReal := by
  have hT : T ∈ hitSet T A m := Or.inl rfl
  rw [first,csInf_lt_iff (OrderBot.bddBelow _) ⟨T,hT⟩]
  constructor
  · rintro ⟨s,hs,hst⟩
    rcases hs with h|h
    · exact Or.inl (h ▸ hst)
    obtain ⟨q,hq,ht⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hst)
    have hp := (NNReal.coe_nonneg s).trans hq.le
    exact Or.inr ⟨q,(Real.toNNReal_lt_iff_lt_coe hp).mpr ht, h.2.trans (ha
      (NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hp] using hq.le)))⟩
  · rintro (h|⟨q,hq,h⟩)
    · exact ⟨T,hT,h⟩
    rcases le_total (q:ℝ).toNNReal T with he|he
    · exact ⟨_,Or.inr ⟨he,h⟩,hq⟩
    · exact ⟨T,hT,he.trans_lt hq⟩

theorem first_top (ha : Monotone A) (hm : A T < m) : first T A m = T := by
  refine le_antisymm first_le (le_csInf ⟨T,Or.inl rfl⟩ ?_)
  intro t h
  rcases h with h|h
  · exact h.ge
  exact (hm.not_ge (h.2.trans (ha h.1))).elim

theorem first_cap (ν : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ≥0∞)
    (rep : ∀ t : ℝ≥0, A t = ∫⁻ z in {z : ℝ × ℝ | z.1 < (t:ℝ)}, f z ∂ν)
    (h0 : A 0 = 0) : A (first T A m) ≤ m := by
  by_cases h : first T A m = 0
  · rw [h,h0]; exact zero_le
  have ht : 0 < first T A m := pos_iff_ne_zero.mpr h
  rw [rep]
  apply cap
  intro r hr
  have hs : r.toNNReal < first T A m := by
    rcases le_total 0 r with hp|hp
    · exact (Real.toNNReal_lt_iff_lt_coe hp).mpr hr
    · simpa [Real.toNNReal_of_nonpos hp] using ht
  have hb := (first_before hs).le
  rw [rep] at hb
  exact (lintegral_mono_set (show {z : ℝ × ℝ | z.1 < r} ⊆
    {z | z.1 < (r.toNNReal:ℝ)} from fun _ hz => lt_of_lt_of_le hz (Real.le_coe_toNNReal _))).trans hb

theorem fatou {U : Ω → ℝ≥0∞} {X : ℕ → Ω → ℝ≥0∞}
    {C : ℝ≥0∞} (B : Ω → ℝ≥0 → ℝ≥0∞) (ha : ∀ᵐ ω ∂P, Monotone (B ω))
    (hf : ∀ᵐ ω ∂P, B ω T ≠ ∞) (hx : ∀ n, Measurable (X n))
    (hpre : ∀ᵐ ω ∂P, ∀ n : ℕ, first T (B ω) (n+1) = T → U ω ≤ X n ω)
    (hb : ∀ n, (∫⁻ ω, X n ω ∂P) ≤ C) : (∫⁻ ω, U ω ∂P) ≤ C := by
  refine le_trans ?_ ((lintegral_liminf_le (μ:=P) (u:=atTop) hx).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ha,hf,hpre] with ω hω hfin he
    obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hfin
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact he n (first_top hω (hk.trans_le ((Nat.cast_le.mpr hn).trans le_self_add)))
  · refine liminf_le_of_le (by isBoundedDefault) ?_
    intro d hd
    obtain ⟨n,hn⟩ := hd.exists
    exact hn.trans (hb n)

theorem first_meas {B : Ω → ℝ≥0 → ℝ≥0∞} (ha : ∀ ω, Monotone (B ω))
    (t : ℝ≥0) (hB : ∀ s < t, Measurable (fun ω => B ω s)) :
    MeasurableSet {ω | first T (B ω) m < t} := by
  by_cases ht : T < t
  · have h : {ω | first T (B ω) m < t} = univ :=
      eq_univ_of_forall (fun _ => lt_of_le_of_lt first_le ht)
    rw [h]
    exact MeasurableSet.univ
  have h : {ω | first T (B ω) m < t} =
      ⋃ q : ℚ, {ω | (q:ℝ).toNNReal < t ∧ m ≤ B ω (q:ℝ).toNNReal} := by
    ext ω
    simp only [mem_ofPred_eq, first_lt (ha ω), mem_iUnion, ht, false_or]
  rw [h]
  apply MeasurableSet.iUnion
  intro q
  by_cases hq : (q:ℝ).toNNReal < t
  · simp only [hq, true_and]
    exact measurableSet_le measurable_const (hB _ hq)
  · simp [hq]

theorem first_stop {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {B : Ω → ℝ≥0 → ℝ≥0∞} (ha : ∀ ω, Monotone (B ω))
    (hB : ∀ t, Measurable[F t] (fun ω => B ω t)) :
    IsStoppingTime F (fun ω => (first T (B ω) m : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [WithTop.coe_lt_coe]
  exact first_meas (mΩ:=F t) ha t (fun s hs => (hB s).mono (F.mono hs.le) le_rfl)

end Unified.Local16.RootAux
