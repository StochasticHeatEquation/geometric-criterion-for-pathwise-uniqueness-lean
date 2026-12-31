import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace SHEUnified.Group12.Count
universe v

def V (C q u : ℝ) := (1 + u / C) ^ (-q)
def charge (B C u : ℝ) : ℝ := if C < u then Real.exp B else 1

variable {B l C q p P u v : ℝ}

lemma V_bounds (hc : 1 ≤ C) (hq : 0 < q) (hu : 0 ≤ u) :
    0 ≤ V C q u ∧ V C q u ≤ 1 := by
  have cp : 0 < C := by linarith
  have h : 1 ≤ 1 + u / C := le_add_of_nonneg_right (div_nonneg hu cp.le)
  exact ⟨Real.rpow_nonneg (zero_le_one.trans h) _,
    Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hq.le)⟩

lemma charge_bounds (hb : 0 < B) (C u : ℝ) :
    0 ≤ charge B C u ∧ charge B C u ≤ Real.exp B := by
  unfold charge
  split
  · exact ⟨(Real.exp_pos _).le,le_rfl⟩
  · exact ⟨zero_le_one,Real.one_le_exp hb.le⟩

lemma tail_to_V (hc : 1 ≤ C) (hq : 0 < q) (hu : 0 ≤ u) :
    (1 + u) ^ (-q) ≤ V C q u := by
  have cp : 0 < C := by linarith
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (div_le_self hu hc)) (neg_nonpos.mpr hq.le)

lemma good (hl : 1 < l) (hc : 1 ≤ C) (hq : 0 < q)
    (hcontract : Real.exp B * (2 / (1+l)) ^ q ≤ 1)
    (hu : 0 ≤ u) (h : l*u ≤ v) :
    charge B C u * V C q v ≤ V C q u := by
  have cp : 0 < C := by linarith
  have lp : 0 < 1 + l := by linarith
  unfold charge V
  split
  next high =>
    have base : (1+l)/2 * (1+u/C) ≤ 1+v/C := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr high.le)]
    have inv : ((1+l)/2) ^ (-q) = (2/(1+l)) ^ q := by
      rw [Real.rpow_neg_eq_inv_rpow,inv_div]
    calc
      _ ≤ Real.exp B * ((1+l)/2 * (1+u/C)) ^ (-q) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) base (by linarith)) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),inv,← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hcontract
  next =>
    rw [one_mul]
    have uv : u ≤ v := (le_mul_of_one_le_left hu hl.le).trans h
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by gcongr) (neg_nonpos.mpr hq.le)

/-- The cutoff is selected before introducing the probability space, variables
    or time index. Below R the trivial bound suffices. Above R pay for one miss. -/
theorem choose_cut (B P : ℝ) (hq : 0 < q) (hp : q < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      (charge B C u ≤ 2 * V C q u ∨
        Real.exp B * (P * (1+u) ^ (-p)) ≤ V C q u) := by
  obtain ⟨R,hR,hpow⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
      (eventually_ge_atTop (Real.exp B * P)))).exists
  have t : Tendsto (fun x : ℝ => 1 + R/x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ))).add
      ((tendsto_const_nhds (x := R)).div_atTop tendsto_id)
  have t' : Tendsto (fun x => 2 * V x q R) atTop (𝓝 2) := by
    simpa [V] using (t.rpow_const (p := -q) (.inl one_ne_zero)).const_mul 2
  obtain ⟨C,rc,close⟩ := ((eventually_ge_atTop R).and
    (t'.eventually (lt_mem_nhds (show (1:ℝ) < 2 by norm_num)))).exists
  have cp : 0 < C := by linarith
  refine ⟨C,hR.trans rc,fun u hu => ?_⟩
  rcases le_or_gt u R with low | high
  · left
    rw [charge,ite_eq_right (not_lt.mpr (low.trans rc))]
    change (1:ℝ) < 2 * V C q R at close
    exact close.le.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hq.le))
      (by norm_num)
  · right
    have b : Real.exp B * P ≤ (1+u) ^ (p-q) := le_trans hpow
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    rw [← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
    rw [← Real.rpow_add (by positivity),show p-q + -p = -q by ring]
    exact tail_to_V (hR.trans rc) hq hu

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
  {U U' : Ω → ℝ}

def miss (l : ℝ) (U U' : Ω → ℝ) :=
  {x | U' x < l * U x}.indicator (fun _ => (1:ℝ))

lemma charge_m (h : Measurable[m] U) (B C : ℝ) :
    Measurable[m] (fun x => charge B C (U x)) :=
  Measurable.ite (measurableSet_lt measurable_const h) measurable_const measurable_const

lemma V_m (h : Measurable[m] U) (C q : ℝ) :
    Measurable[m] (fun x => V C q (U x)) := by
  unfold V
  fun_prop

variable [IsProbabilityMeasure Q]

lemma V_int (hc : 1 ≤ C) (hq : 0 < q) (hm : Measurable U) (hu : 0 ≤ᵐ[Q] U) :
    Integrable (fun x => V C q (U x)) Q := by
  apply (integrable_const (μ := Q) (1:ℝ)).mono' (V_m hm C q).aestronglyMeasurable
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (V_bounds hc hq hx).1]
  exact (V_bounds hc hq hx).2

lemma next_int (hb : 0 < B) (hc : 1 ≤ C) (hq : 0 < q)
    (hm : Measurable U) (hm' : Measurable U') (hu' : 0 ≤ᵐ[Q] U') :
    Integrable (fun x => charge B C (U x) * V C q (U' x)) Q :=
  (V_int hc hq hm' hu').bdd_mul (c := Real.exp B) (charge_m hm B C).aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (charge_bounds hb C (U x)).1]
      exact (charge_bounds hb C (U x)).2)

theorem choose_q (hl : 1 < l) (B : ℝ) :
    ∃ q : ℝ, 0 < q ∧ Real.exp B * (2/(1+l)) ^ q ≤ 1 := by
  have lp : 0 < 1+l := by linarith
  have b : 2/(1+l) < 1 := (div_lt_one lp).mpr (by linarith)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) b).const_mul (Real.exp B)
  rw [mul_zero] at ht
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  refine ⟨n,by exact_mod_cast (show 0 < n from hn),?_⟩
  rw [Real.rpow_natCast]
  exact le_of_lt hh


def mass (B C : ℝ) (U : ℕ → Ω → ℝ) (i : ℕ) (x : Ω) :=
  ∏ j ∈ Finset.Ico 3 i, charge B C (U j x)

def count (C : ℝ) (U : ℕ → Ω → ℝ) (N : ℕ) (x : Ω) :=
  ((Finset.Icc 3 N).filter (fun j => C < U j x)).card

lemma mass_exp (B C : ℝ) (U : ℕ → Ω → ℝ) (i : ℕ) (x : Ω) :
    mass B C U i x = Real.exp
      ((((Finset.Ico 3 i).filter (fun j => C < U j x)).card : ℝ) * B) := by
  unfold mass charge
  rw [Finset.prod_ite (p := fun j => C < U j x) (fun _ => Real.exp B) (fun _ => 1)]
  simp [Real.exp_natCast_mul]

lemma mass_next (hi : 3 ≤ i) (B C : ℝ) (U : ℕ → Ω → ℝ) (x : Ω) :
    mass B C U (i+1) x = mass B C U i x * charge B C (U i x) :=
  Finset.prod_Ico_succ_top hi (fun j => charge B C (U j x))

lemma mass_pos (B C : ℝ) (U : ℕ → Ω → ℝ) (i : ℕ) (x : Ω) :
    0 ≤ mass B C U i x := by
  rw [mass_exp]
  exact (Real.exp_pos _).le

lemma mass_bdd (hb : 0 < B) (C : ℝ) (U : ℕ → Ω → ℝ) (i : ℕ) :
    ∃ b : ℝ, ∀ x, ‖mass B C U i x‖ ≤ b := by
  refine ⟨Real.exp (((Finset.Ico 3 i).card : ℝ) * B),fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (mass_pos _ _ _ _ _),mass_exp,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hb.le


/-- Conditional upper bound on a probability space in integral form.
    Tests are all nonnegative bounded sub-sigma-field measurable functions. -/
def CondUpper (Q : Measure Ω) (G : MeasurableSpace Ω) (f g : Ω → ℝ) : Prop :=
  ∀ D : Ω → ℝ, Measurable[G] D → (∀ x, 0 ≤ D x) → (∃ b : ℝ, ∀ x, ‖D x‖ ≤ b) →
    (∫ x, D x * f x ∂Q) ≤ ∫ x, D x * g x ∂Q


/-- A conditional expectation version is characterized here by the
    usual bounded measurable test identity. -/
def Version (Q : Measure Ω) (G : MeasurableSpace Ω) (f Z : Ω → ℝ) : Prop :=
  Measurable[G] Z ∧ Integrable Z Q ∧
  ∀ D : Ω → ℝ, Measurable[G] D → (∀ x, 0 ≤ D x) → (∃ b : ℝ, ∀ x, ‖D x‖ ≤ b) →
    (∫ x, D x * f x ∂Q) = ∫ x, D x * Z x ∂Q

omit [IsProbabilityMeasure Q] in
lemma upper_iff {G : MeasurableSpace Ω} (hg : G ≤ m)
    {f g Z : Ω → ℝ} (hz : Version Q G f Z) (mg : Measurable[G] g) (ig : Integrable g Q) :
    CondUpper Q G f g ↔ Z ≤ᵐ[Q] g := by
  constructor
  · intro h
    let A := {x | g x < Z x}
    let D := A.indicator (fun _ => (1:ℝ))
    have md : Measurable[G] D := measurable_const.indicator (measurableSet_lt mg hz.1)
    have nn (x) : 0 ≤ D x := indicator_nonneg (fun _ _ => zero_le_one) x
    have b (x) : ‖D x‖ ≤ 1 := by by_cases p : x ∈ A <;> simp [D,p]
    have cmp := h D md nn ⟨1,b⟩
    rw [hz.2.2 D md nn ⟨1,b⟩] at cmp
    have mm := (md.mono hg le_rfl).aestronglyMeasurable (μ := Q)
    have iz := hz.2.1.bdd_mul mm (.of_forall b)
    have iy := ig.bdd_mul mm (.of_forall b)
    let L x := D x * Z x - D x * g x
    have nl : 0 ≤ L := by
      intro x
      change 0 ≤ D x * Z x - D x * g x
      by_cases p : x ∈ A
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_of_lt p) (nn x))
      · simp [D,p]
    have zero : (∫ x, L x ∂Q) = 0 := by
      refine le_antisymm ?_ (integral_nonneg nl)
      unfold L
      rw [integral_sub iz iy]
      exact sub_nonpos.mpr cmp
    have ae := (integral_eq_zero_iff_of_nonneg nl (iz.sub iy)).mp zero
    filter_upwards [ae] with x hx
    by_contra bad
    have hx' : x ∈ A := lt_of_not_ge bad
    change D x * Z x - D x * g x = 0 at hx
    simp [D,hx'] at hx
    exact bad (le_of_eq (sub_eq_zero.mp hx))
  · intro ae D md nn bd
    rw [hz.2.2 D md nn bd]
    obtain ⟨b,hb⟩ := bd
    have mm := (md.mono hg le_rfl).aestronglyMeasurable (μ := Q)
    exact integral_mono_ae (hz.2.1.bdd_mul mm (.of_forall hb)) (ig.bdd_mul mm (.of_forall hb))
      (ae.mono fun x hx => mul_le_mul_of_nonneg_left hx (nn x))

lemma polynomial_int (Q : Measure Ω) [IsProbabilityMeasure Q] (hm : Measurable[m] U)
    (hu : 0 ≤ᵐ[Q] U) (hp : 0 < p) (P : ℝ) :
    Integrable (fun x => P * (1+U x)^(-p)) Q := by
  have h : Integrable (fun x => V 1 p (U x)) Q := V_int le_rfl hp hm hu
  simpa [V] using h.const_mul P

theorem tested_high_count_step (hb : 0 < B) (hl : 1 < l) (hq : 0 < q)
    (hcontract : Real.exp B * (2 / (1+l)) ^ q ≤ 1) (hp : q < p) (P : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        {G : MeasurableSpace Ω} (_ : G ≤ m) (U U' : Ω → ℝ)
        (_ : Measurable[G] U) (_ : Measurable[m] U')
        (_ : 0 ≤ᵐ[Q] U) (_ : 0 ≤ᵐ[Q] U'),
        CondUpper Q G (miss l U U') (fun x => P * (1+U x) ^ (-p)) →
        CondUpper Q G (fun x => charge B C (U x) * V C q (U' x))
          (fun x => 2 * V C q (U x)) := by
  obtain ⟨C,hc,cut⟩ := choose_cut B P hq hp
  refine ⟨C,hc,?_⟩
  intro Ω m Q iQ G hg U U' hm hm' hu hu' tail D md pd bd
  let S := {x | charge B C (U x) ≤ 2 * V C q (U x)}
  have ms : MeasurableSet[G] S :=
    measurableSet_le (charge_m hm B C) (measurable_const.mul (V_m hm C q))
  let E := Sᶜ.indicator (fun x => D x * Real.exp B)
  have me : Measurable[G] E := (md.mul measurable_const).indicator ms.compl
  have pe (x) : 0 ≤ E x := indicator_nonneg (fun x _ => mul_nonneg (pd x) (Real.exp_pos _).le) x
  obtain ⟨R,hR⟩ := bd
  have be (x) : ‖E x‖ ≤ max 0 (R * Real.exp B) := by
    unfold E
    by_cases h : x ∈ Sᶜ
    · rw [indicator_of_mem h,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right (hR x) (Real.exp_pos _).le).trans (le_max_right _ _)
    · rw [indicator_of_notMem h,norm_zero]
      exact le_max_left _ _
  let I := miss l U U'
  let f x := charge B C (U x) * V C q (U' x)
  let g x := 2 * V C q (U x)
  let T x := P * (1+U x)^(-p)
  have um : Measurable[m] U := hm.mono hg le_rfl
  have ii : Integrable I Q := (integrable_const (1:ℝ)).indicator
    (measurableSet_lt hm' (measurable_const.mul um))
  have it : Integrable T Q := polynomial_int Q um hu (hq.trans hp) P
  have df : Integrable (fun x => D x * f x) Q :=
    (next_int hb hc hq um hm' hu').bdd_mul
      (md.mono hg le_rfl).aestronglyMeasurable (.of_forall hR)
  have dg : Integrable (fun x => D x * g x) Q :=
    ((V_int hc hq um hu).const_mul (2:ℝ)).bdd_mul
      (md.mono hg le_rfl).aestronglyMeasurable (.of_forall hR)
  have et := it.bdd_mul (me.mono hg le_rfl).aestronglyMeasurable (.of_forall be)
  have ei := ii.bdd_mul (me.mono hg le_rfl).aestronglyMeasurable (.of_forall be)
  have cmp : (∫ x, D x * f x + E x * T x ∂Q) ≤ ∫ x, D x * g x + E x * I x ∂Q := by
    apply integral_mono_ae (df.add et) (dg.add ei)
    filter_upwards [hu,hu'] with x hx hy
    change D x * f x + E x * T x ≤ D x * g x + E x * I x
    have cheap : f x ≤ charge B C (U x) :=
      mul_le_of_le_one_right (charge_bounds hb C (U x)).1 (V_bounds hc hq hy).2
    by_cases small : x ∈ S
    · have eo : E x = 0 := indicator_of_notMem (notMem_compl_iff.mpr small) _
      rw [eo,zero_mul,zero_mul,add_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (cheap.trans small) (pd _)
    · have costly : Real.exp B * T x ≤ V C q (U x) := (cut _ hx).resolve_left small
      have pay : E x = D x * Real.exp B := indicator_of_mem (mem_compl small) _
      have one : f x ≤ V C q (U x) + Real.exp B * I x := by
        by_cases h : U' x < l * U x
        · have h1 : I x = 1 := indicator_of_mem (show x ∈ {z | U' z < l * U z} from h) _
          rw [h1,mul_one]
          exact (cheap.trans (charge_bounds hb C (U x)).2).trans
            (le_add_of_nonneg_left (V_bounds hc hq hx).1)
        · have h0 : I x = 0 := indicator_of_notMem (show x ∉ {z | U' z < l * U z} from h) _
          rw [h0,mul_zero,add_zero]
          exact good hl hc hq hcontract hx (le_of_not_gt h)
      rw [pay,mul_assoc (D x),mul_assoc (D x),← mul_add,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (pd x)
      unfold g
      linarith
  rw [integral_add df et,integral_add dg ei] at cmp
  have miss_pay : (∫ x, E x * I x ∂Q) ≤ ∫ x, E x * T x ∂Q :=
    tail E me pe ⟨_,be⟩
  change (∫ x, D x * f x ∂Q) ≤ ∫ x, D x * g x ∂Q
  linarith

lemma mass_meas {Ω : Type*} {G : ℕ → MeasurableSpace Ω} {U : ℕ → Ω → ℝ}
    {N i : ℕ} (hmono : Monotone G)
    (hm : ∀ j, 3 ≤ j → j ≤ N → Measurable[G j] (U j))
    (hi : i ≤ N+1) (B C : ℝ) :
    Measurable[G i] (mass B C U i) := by
  apply Finset.measurable_prod (f := fun j x => charge B C (U j x))
  intro j hj
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hj
  exact charge_m ((hm j lo (Nat.le_of_lt_succ (lt.trans_le hi))).mono
    (hmono lt.le) le_rfl) B C

/-- The same constants work for every horizon and filtered space with the
    indicated tail constants. Only p=q+1 is used. -/
theorem tested_weighted_high_count (hb : 0 < B) (hl : 1 < l) (P : ℝ → ℝ)
    (hp : ∀ p, 0 < p → 0 ≤ P p) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
      ∀ (N : ℕ), 3 ≤ N →
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (G : ℕ → MeasurableSpace Ω) (_ : Monotone G) (_ : ∀ i, G i ≤ m) (U : ℕ → Ω → ℝ) (W : Ω → ℝ),
      (∀ i, 3 ≤ i → i ≤ N → Measurable[G i] (U i)) →
      (∀ i, 3 ≤ i → i ≤ N → 0 ≤ᵐ[Q] U i) →
      Integrable W Q → 0 ≤ᵐ[Q] W →
      (∀ p : ℝ, 0 < p → ∀ i, 3 ≤ i → i < N →
        CondUpper Q (G i) (miss l (U i) (U (i+1)))
          (fun x => P p * (1 + U i x) ^ (-p))) →
      (∀ p : ℝ, 0 < p → CondUpper Q (G N) W
          (fun x => P p * (1 + U N x) ^ (-p))) →
      (∫ x, {x | (N:ℝ)/8 < count C U N x}.indicator W x ∂Q) ≤
        K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨q,hq,contract⟩ := choose_q hl B
  let p := q+1
  have qp : q < p := by unfold p; linarith
  have pp := hq.trans qp
  obtain ⟨C,hc,step⟩ := tested_high_count_step.{v} hb hl hq contract qp (P p)
  refine ⟨C,P p,hc,hp p pp,?_⟩
  intro N hn Ω m Q iQ G hmono hle U W hm hu iw hw tail term
  let T (i : ℕ) (x : Ω) := V C q (U i x)
  have um (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ N) : Measurable (U i) :=
    (hm _ lo hi).mono (hle i) le_rfl
  have it (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ N) : Integrable (T i) Q :=
    V_int hc hq (um i lo hi) (hu _ lo hi)
  have bound (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ N) :
      (∫ x, mass B C U i x * T i x ∂Q) ≤ (2:ℝ)^i := by
    induction i,lo using Nat.le_induction with
    | base =>
      have e : mass B C U 3 = fun _ => 1 := by funext x; simp [mass]
      rw [e]
      simp only [one_mul]
      calc
        _ ≤ ∫ _ : Ω, (1:ℝ) ∂Q :=
          integral_mono_ae (it 3 le_rfl hn) (integrable_const _) (by
            filter_upwards [hu 3 le_rfl hn] with x hx
            exact (V_bounds hc hq hx).2)
        _ ≤ _ := by norm_num
    | succ i lo ih =>
      have lt : i < N := hi
      have lo' := lo.trans (Nat.le_succ i)
      let X x := charge B C (U i x) * V C q (U (i+1) x)
      have st := step Q (hle i) (U i) (U (i+1)) (hm i lo lt.le)
        (um _ lo' hi) (hu _ lo lt.le) (hu _ lo' hi) (tail p pp i lo lt)
      calc
        _ = ∫ x, mass B C U i x * X x ∂Q := by
          simp only [mass_next lo,X,T,mul_assoc]
        _ ≤ ∫ x, mass B C U i x * (2 * T i x) ∂Q :=
          st _ (mass_meas hmono hm (lt.le.trans (Nat.le_succ N)) B C)
            (mass_pos _ _ _ _) (mass_bdd hb C U i)
        _ = 2 * ∫ x, mass B C U i x * T i x ∂Q := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact .of_forall fun x => by ring
        _ ≤ _ := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (ih lt.le) (by norm_num)
  have last : CondUpper Q (G N) W (fun x => P p * T N x) := by
    intro D md pd bd
    apply (term p pp D md pd bd).trans
    obtain ⟨R,bnd⟩ := bd
    have ad := (md.mono (hle N) le_rfl).aestronglyMeasurable (μ := Q)
    have left := polynomial_int Q (um N hn le_rfl) (hu _ hn le_rfl) pp (P p)
    have right := (it N hn le_rfl).const_mul (P p)
    apply integral_mono_ae (left.bdd_mul ad (.of_forall bnd)) (right.bdd_mul ad (.of_forall bnd))
    filter_upwards [hu N hn le_rfl] with x hx0
    change 0 ≤ U N x at hx0
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx0)
        (neg_le_neg qp.le)).trans (tail_to_V hc hq hx0)) (hp p pp)) (pd x)
  have wm : (∫ x, mass B C U N x * W x ∂Q) ≤ P p * 2^N := by
    calc
      _ ≤ ∫ x, mass B C U N x * (P p * T N x) ∂Q :=
        last _ (mass_meas hmono hm (Nat.le_succ N) B C) (mass_pos _ _ _ _)
          (mass_bdd hb C U N)
      _ = P p * ∫ x, mass B C U N x * T N x ∂Q := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun x => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound N hn le_rfl) (hp p pp)
  let E := {x | (N:ℝ)/8 < count C U N x}
  let d := -B*((N:ℝ)/8-1)
  have eq (x : Ω) : mass B C U (N+1) x = Real.exp ((count C U N x : ℝ) * B) := by
    have eqI : Finset.Ico 3 (N+1) = Finset.Icc 3 N := by
      ext j
      simp
    rw [mass_exp,eqI]
    rfl
  have e : E = {x | Real.exp ((N:ℝ)/8 * B) < mass B C U (N+1) x} := by
    ext x
    simp only [E,mem_ofPred_eq,eq,Real.exp_lt_exp,mul_lt_mul_iff_left₀ hb]
  have em : MeasurableSet E := by
    rw [e]
    exact measurableSet_lt measurable_const
      ((mass_meas hmono hm (i := N+1) le_rfl B C).mono (hle (N+1)) le_rfl)
  obtain ⟨b,bd⟩ := mass_bdd hb C U N
  have mw : Integrable (fun x => mass B C U N x * W x) Q :=
    iw.bdd_mul ((mass_meas hmono hm (Nat.le_succ N) B C).mono (hle _) le_rfl).aestronglyMeasurable
      (.of_forall bd)
  calc
    _ ≤ ∫ x, mass B C U N x * W x * Real.exp d ∂Q := by
      apply integral_mono_ae (iw.indicator em) (mw.mul_const _)
      filter_upwards [hw] with x wx
      change 0 ≤ W x at wx
      by_cases h : x ∈ E
      · rw [indicator_of_mem h]
        have r : Real.exp (-d) * Real.exp B ≤ mass B C U N x * Real.exp B := by
          apply le_trans _ (mul_le_mul_of_nonneg_left (charge_bounds hb C (U N x)).2
            (mass_pos B C U N x))
          rw [← mass_next hn,eq,← Real.exp_add,Real.exp_le_exp]
          change (N:ℝ)/8 < (count C U N x : ℝ) at h
          unfold d
          nlinarith [mul_le_mul_of_nonneg_right h.le hb.le]
        have z : Real.exp (-d) ≤ mass B C U N x :=
          le_of_mul_le_mul_right r (Real.exp_pos _)
        calc
          W x = Real.exp (-d) * W x * Real.exp d := by
            rw [mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z wx)
            (Real.exp_pos _).le
      · rw [indicator_of_notMem h]
        exact mul_nonneg (mul_nonneg (mass_pos _ _ _ _ _) wx) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right wm (Real.exp_pos _).le


theorem high_count_versions (hb : 0 < B) (hl : 1 < l) (hq : 0 < q)
    (hcontract : Real.exp B * (2 / (1+l)) ^ q ≤ 1) (hp : q < p) (P : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
        {G : MeasurableSpace Ω} (_ : G ≤ m) (U U' J Z : Ω → ℝ)
        (_ : Measurable[G] U) (_ : Measurable[m] U')
        (_ : 0 ≤ᵐ[Q] U) (_ : 0 ≤ᵐ[Q] U'),
        Version Q G (miss l U U') J →
        Version Q G (fun x => charge B C (U x) * V C q (U' x)) Z →
        J ≤ᵐ[Q] (fun x => P * (1+U x) ^ (-p)) →
        Z ≤ᵐ[Q] (fun x => 2 * V C q (U x)) := by
  obtain ⟨C,hc,step⟩ := tested_high_count_step.{v} hb hl hq hcontract hp P
  refine ⟨C,hc,?_⟩
  intro Ω m Q iQ G hg U U' J Z hm hm' hu hu' vj vz tail
  have um := hm.mono hg le_rfl
  have mg : Measurable[G] (fun x => P*(1+U x)^(-p)) := by fun_prop
  have prob := (upper_iff hg vj mg (polynomial_int Q um hu (hq.trans hp) P)).mpr tail
  exact (upper_iff hg vz (measurable_const.mul (V_m hm C q))
    ((V_int hc hq um hu).const_mul 2)).mp (step Q hg U U' hm hm' hu hu' prob)

theorem weighted_high_count_versions (hb : 0 < B) (hl : 1 < l) (P : ℝ → ℝ) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
      ∀ (N : ℕ), 3 ≤ N →
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (G : ℕ → MeasurableSpace Ω) (_ : Monotone G) (_ : ∀ i, G i ≤ m) (U : ℕ → Ω → ℝ) (W : Ω → ℝ)
      (J : ℕ → Ω → ℝ) (Z : Ω → ℝ),
      (∀ i, 3 ≤ i → i ≤ N → Measurable[G i] (U i)) →
      (∀ i, 3 ≤ i → i ≤ N → 0 ≤ᵐ[Q] U i) →
      Integrable W Q → 0 ≤ᵐ[Q] W →
      (∀ i, 3 ≤ i → i < N → Version Q (G i) (miss l (U i) (U (i+1))) (J i)) →
      Version Q (G N) W Z →
      (∀ p : ℝ, 0 < p → ∀ i, 3 ≤ i → i < N →
        J i ≤ᵐ[Q] (fun x => P p * (1 + U i x) ^ (-p))) →
      (∀ p : ℝ, 0 < p → Z ≤ᵐ[Q] (fun x => P p * (1 + U N x) ^ (-p))) →
      (∫ x, {x | (N:ℝ)/8 < count C U N x}.indicator W x ∂Q) ≤
        K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  let T := fun p => max 0 (P p)
  obtain ⟨C,K,hc,hk,bound⟩ := tested_weighted_high_count.{v} hb hl T
    (fun _ _ => le_max_left _ _)
  refine ⟨C,K,hc,hk,?_⟩
  intro N hn Ω m Q iQ G hmono hle U W J Z hm hu iw hw vj vz tail term
  have go (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ N) (p : ℝ) (pp : 0 < p)
      {I D : Ω → ℝ} (vi : Version Q (G i) I D)
      (bd : D ≤ᵐ[Q] fun x => P p * (1 + U i x) ^ (-p)) :
      CondUpper Q (G i) I (fun x => T p * (1 + U i x) ^ (-p)) := by
    have mg : Measurable[G i] (fun x => T p * (1 + U i x) ^ (-p)) :=
      by have hmi := hm i lo hi; fun_prop
    have pol := polynomial_int Q ((hm i lo hi).mono (hle i) le_rfl) (hu i lo hi) pp (T p)
    apply (upper_iff (hle i) vi mg pol).mpr
    filter_upwards [bd,hu i lo hi] with x hx px
    change 0 ≤ U i x at px
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact bound N hn Q G hmono hle U W hm hu iw hw
    (fun p pp i lo hi => go i lo hi.le p pp (vj i lo hi) (tail p pp i lo hi))
    (fun p pp => go N hn le_rfl p pp vz (term p pp))

end SHEUnified.Group12.Count
end

#check SHEUnified.Group12.Count.high_count_versions
#print axioms SHEUnified.Group12.Count.high_count_versions
#check SHEUnified.Group12.Count.upper_iff
#print axioms SHEUnified.Group12.Count.upper_iff
#check SHEUnified.Group12.Count.tested_high_count_step
#print axioms SHEUnified.Group12.Count.tested_high_count_step
#check SHEUnified.Group12.Count.tested_weighted_high_count
#print axioms SHEUnified.Group12.Count.tested_weighted_high_count

#check SHEUnified.Group12.Count.weighted_high_count_versions
#print axioms SHEUnified.Group12.Count.weighted_high_count_versions
