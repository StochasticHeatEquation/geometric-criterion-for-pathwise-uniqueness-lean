import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SHEUnified.Group12.Order
variable {E : Type*} [TopologicalSpace E] {Rle : E → E → Prop}

def Separates (Rle : E → E → Prop) :=
  ∀ x y, ¬ Rle y x → ∃ I : E → ℝ, Continuous I ∧
    (∀ u v, Rle v u → I v ≤ I u) ∧ I x < I y

variable (sepTest : Separates Rle)

def downTest (Rle : E → E → Prop) (f : E → ℝ) := ∀ x y, Rle y x → f x ≤ f y

private def good (Rle : E → E → Prop) (f : E → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ downTest Rle f

include sepTest in
private theorem pair_cut (x y : E) (h : ¬ Rle y x) :
    ∃ f, good Rle f ∧ (∀ᶠ z in 𝓝 x, f z = 1) ∧ (∀ᶠ z in 𝓝 y, f z = 0) := by
  obtain ⟨I,ci,mono,gap⟩ := sepTest x y h
  obtain ⟨a,xa,ay⟩ := exists_between (show I x < I y from gap)
  obtain ⟨b,ab,by'⟩ := exists_between ay
  have d := sub_pos.mpr ab
  let f := fun ν => max 0 (min 1 ((b-I ν)/(b-a)))
  refine ⟨f,⟨?_,?_,?_⟩,?_,?_⟩
  · exact continuous_const.max (continuous_const.min
      ((continuous_const.sub ci).div_const _))
  · intro z
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · intro u v le
    have iv : I v ≤ I u := mono u v le
    exact max_le_max le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub_left iv b) d.le))
  · filter_upwards [ci.continuousAt.eventually (gt_mem_nhds xa)] with z hz
    have one : 1 ≤ (b-I z)/(b-a) := (one_le_div d).mpr (sub_le_sub_left hz.le _)
    exact (congrArg (max (0:ℝ)) (min_eq_left one)).trans (max_eq_right zero_le_one)
  · filter_upwards [ci.continuousAt.eventually (lt_mem_nhds by')] with z hz
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) d.le))

include sepTest in
private theorem cut_right {B : Set E} (hb : IsCompact B) (x : E)
    (sep : ∀ y ∈ B, ¬ Rle y x) :
    ∃ f, good Rle f ∧ (∀ᶠ z in 𝓝 x, f z = 1) ∧ ∀ y ∈ B, f y = 0 := by
  refine hb.induction_on (p := fun S => ∃ f, good Rle f ∧
    (∀ᶠ z in 𝓝 x, f z = 1) ∧ ∀ y ∈ S, f y = 0) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 1,⟨continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,
      fun _ _ _ => le_rfl⟩,Eventually.of_forall fun _ => rfl,by simp⟩
  · rintro S T st ⟨f,g,e,h⟩
    exact ⟨f,g,e,fun y hy => h y (st hy)⟩
  · rintro S T ⟨f,⟨cf,pf,df⟩,ef,hf⟩ ⟨g,⟨cg,pg,dg⟩,eg,hg⟩
    refine ⟨fun z => min (f z) (g z),⟨cf.min cg,fun z =>
      ⟨le_min (pf z).1 (pg z).1,(min_le_left _ _).trans (pf z).2⟩,
      fun a b h => min_le_min (df a b h) (dg a b h)⟩,?_,?_⟩
    · filter_upwards [ef,eg] with z h k
      simp [h,k]
    · rintro y (hy|hy)
      · exact (congrArg (fun t => min t (g y)) (hf y hy)).trans (min_eq_left (pg y).1)
      · exact (congrArg (min (f y)) (hg y hy)).trans (min_eq_right (pf y).1)
  · intro y hy
    obtain ⟨f,g,e,h⟩ := pair_cut sepTest x y (sep y hy)
    exact ⟨{z | f z = 0},mem_nhdsWithin_of_mem_nhds h,f,g,e,fun z hz => hz⟩

include sepTest in
theorem compact_order_cut {A B : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ Rle y x) :
    ∃ f : E → ℝ, Continuous f ∧ (∀ z, f z ∈ Icc (0:ℝ) 1) ∧ downTest Rle f ∧
      (∀ x ∈ A, f x = 1) ∧ (∀ y ∈ B, f y = 0) := by
  refine ha.induction_on (p := fun S => ∃ f : E → ℝ, Continuous f ∧
    (∀ z, f z ∈ Icc (0:ℝ) 1) ∧ downTest Rle f ∧ (∀ x ∈ S, f x = 1) ∧
      (∀ y ∈ B, f y = 0)) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩,
      fun _ _ _ => le_rfl,by simp,fun _ _ => rfl⟩
  · rintro S T st ⟨f,c,p,d,h,e⟩
    exact ⟨f,c,p,d,fun z hz => h z (st hz),e⟩
  · rintro S T ⟨f,cf,pf,df,hf,ef⟩ ⟨g,cg,pg,dg,hg,eg⟩
    refine ⟨fun z => max (f z) (g z),cf.max cg,fun z =>
      ⟨(pf z).1.trans (le_max_left _ _),max_le (pf z).2 (pg z).2⟩,
      fun a b h => max_le_max (df a b h) (dg a b h),?_,?_⟩
    · rintro x (hx|hx)
      · exact (congrArg (fun t => max t (g x)) (hf x hx)).trans (max_eq_left (pg x).2)
      · exact (congrArg (max (f x)) (hg x hx)).trans (max_eq_right (pf x).2)
    · intro y hy
      simp [ef y hy,eg y hy]
  · intro x hx
    obtain ⟨f,⟨c,p,d⟩,e,h⟩ := cut_right sepTest hb x (sep x hx)
    exact ⟨{z | f z = 1},mem_nhdsWithin_of_mem_nhds e,f,c,p,d,fun z hz => hz,h⟩


variable [MeasurableSpace E] [BorelSpace E] [T2Space E] {L R : Measure E}
  [IsFiniteMeasure L] [IsFiniteMeasure R]
  [Measure.InnerRegularCompactLTTop L] [Measure.InnerRegularCompactLTTop R]

/- Passing from continuous decreasing tests to lower Borel sets. Both
    compact approximations are internal to the given weak Borel space. -/
include sepTest in
theorem lower_mass
    (test : ∀ f : E → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∃ C : ℝ, ∀ x, f x ≤ C) → downTest Rle f → (∫ x, f x ∂L) ≤ ∫ x, f x ∂R)
    {A : Set E} (ma : MeasurableSet A)
    (down : ∀ x ∈ A, ∀ y : E, Rle y x → y ∈ A) : L A ≤ R A := by
  by_contra! bad
  obtain ⟨S,sa,cs,gap⟩ := ma.exists_lt_isCompact_of_ne_top (measure_ne_top L A) bad
  have g : R.real A < L.real S :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr gap
  let ε := (L.real S - R.real A)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr g)
  obtain ⟨T,ta,ct,approx⟩ := ma.compl.exists_isCompact_lt_add (measure_ne_top R _)
    (ENNReal.ofReal_pos.mpr ep).ne'
  have near : R.real Aᶜ < R.real T + ε := by
    have z := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr approx
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ep.le] at z
  obtain ⟨f,cf,pf,df,hS,hT⟩ := compact_order_cut sepTest cs ct
    (fun x hx y hy le => ta hy (down x (sa hx) y le))
  have int (P : Measure E) [IsFiniteMeasure P] : Integrable f P :=
    (integrable_const (1:ℝ)).mono_nonneg cf.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => (pf z).1) (ae_of_all _ fun z => (pf z).2)
  have lo (x : E) : S.indicator (fun _ => (1:ℝ)) x ≤ f x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,hS x hx]
    rw [indicator_of_notMem hx]
    exact (pf x).1
  have hi (x : E) : f x ≤ Tᶜ.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_notMem (show x ∉ Tᶜ from fun h => h hx),hT x hx]
    rw [indicator_of_mem (show x ∈ Tᶜ from hx)]
    exact (pf x).2
  have h := (integral_mono ((integrable_const _).indicator cs.measurableSet) (int L) lo).trans
    ((test f cf (fun x => (pf x).1) ⟨1,fun x => (pf x).2⟩ df).trans
      (integral_mono (int R) ((integrable_const _).indicator ct.measurableSet.compl) hi))
  rw [integral_indicator cs.measurableSet,integral_indicator ct.measurableSet.compl,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  unfold ε at near
  linarith [measureReal_add_measureReal_compl (μ := R) ma,
    measureReal_add_measureReal_compl (μ := R) ct.measurableSet]


private lemma staircase (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) (n : ℕ) :
    let u := ∑ j ∈ Finset.range n, if j*d < x then d else 0
    min x (n*d) ≤ u ∧ u ≤ n*d ∧ u ≤ x+d := by
  induction n with
  | zero => simp [hx,add_nonneg hx hd.le]
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    dsimp only at ih
    by_cases h : n*d < x
    · rw [ite_eq_left h]
      have t := ih.1
      rw [min_eq_right h.le] at t
      refine ⟨(min_le_right _ _).trans ?_,?_,?_⟩ <;> linarith [ih.2.1]
    · rw [ite_eq_right h,add_zero]
      have t := ih.1
      rw [min_eq_left (not_lt.mp h)] at t
      exact ⟨(min_le_left _ _).trans t,by linarith [ih.2.1],ih.2.2⟩

/- Uniform upper step approximations by finitely many lower Borel sets.
    This proof uses no density or atomlessness of the two measures. -/
include sepTest in
theorem decreasing_borel
    (test : ∀ f : E → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∃ C : ℝ, ∀ x, f x ≤ C) → downTest Rle f → (∫ x, f x ∂L) ≤ ∫ x, f x ∂R)
    (f : E → ℝ) (mf : Measurable f) (nf : ∀ x, 0 ≤ f x)
    (bf : ∃ C : ℝ, ∀ x, f x ≤ C) (df : downTest Rle f) :
    (∫ x, f x ∂L) ≤ ∫ x, f x ∂R := by
  classical
  obtain ⟨C,hC⟩ := bf
  have int (P : Measure E) [IsFiniteMeasure P] : Integrable f P :=
    (integrable_const C).mono_nonneg mf.aestronglyMeasurable (ae_of_all _ nf) (ae_of_all _ hC)
  by_contra! gap
  let d := ((∫ x, f x ∂L) - ∫ x, f x ∂R) / (R.real univ + 1)
  have rp : 0 ≤ R.real univ := measureReal_nonneg
  have dp : 0 < d := div_pos (sub_pos.mpr gap) (by positivity)
  have de : d * (R.real univ + 1) = ((∫ x, f x ∂L) - ∫ x, f x ∂R) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (C/d)
  have nc := (div_lt_iff₀ dp).mp hn
  let A (j : ℕ) := {x | j*d < f x}
  let I (j : ℕ) := (A j).indicator (fun _ => d)
  let U x := ∑ j ∈ Finset.range n, I j x
  have ma (j) : MeasurableSet (A j) := measurableSet_lt measurable_const mf
  have mi (P : Measure E) [IsFiniteMeasure P] (j : ℕ) :
      Integrable (I j) P := (integrable_const d).indicator (ma j)
  have ui (P : Measure E) [IsFiniteMeasure P] : Integrable U P :=
    integrable_finsetSum _ fun j _ => mi P j
  have pt (x) : f x ≤ U x ∧ U x ≤ f x + d := by
    have h := staircase d (f x) dp (nf x) n
    have e : U x = ∑ j ∈ Finset.range n, if j*d < f x then d else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases p : j*d < f x <;> simp [I,A,p]
    rw [e]
    exact ⟨(min_eq_left ((hC x).trans nc.le)).symm.le.trans h.1,h.2.2⟩
  have cmp (j) : (∫ x, I j x ∂L) ≤ ∫ x, I j x ∂R := by
    have h : L (A j) ≤ R (A j) :=
      lower_mass sepTest test (ma j) (fun x hx y hy => lt_of_lt_of_le hx (df x y hy))
    unfold I
    rw [integral_indicator_const _ (ma j), integral_indicator_const _ (ma j),
      smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top R _) h) dp.le
  have price : (∫ x, U x ∂L) ≤ ∫ x, U x ∂R := by
    unfold U
    rw [integral_finsetSum _ (fun j _ => mi L j),integral_finsetSum _ (fun j _ => mi R j)]
    exact Finset.sum_le_sum fun j _ => cmp j
  have bad : (∫ x, f x ∂L) ≤ ∫ x, f x + d ∂R :=
    (integral_mono (int L) (ui L) (fun x => (pt x).1)).trans <| price.trans
      (integral_mono (ui R) ((int R).add (integrable_const d)) (fun x => (pt x).2))
  rw [integral_add (int R) (integrable_const d),integral_const,smul_eq_mul] at bad
  linarith

end SHEUnified.Group12.Order
end
#check SHEUnified.Group12.Order.compact_order_cut
#print axioms SHEUnified.Group12.Order.compact_order_cut
#check SHEUnified.Group12.Order.lower_mass
#print axioms SHEUnified.Group12.Order.lower_mass
#check SHEUnified.Group12.Order.decreasing_borel
#print axioms SHEUnified.Group12.Order.decreasing_borel
