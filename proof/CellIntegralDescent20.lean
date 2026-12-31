import Unified.BridgeCompensated
import CellKernel20
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.GiryMonad
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Kernel Ω Ξ} [IsMarkovKernel K]

/-- Projection preserves *outer* measure, including nonmeasurable
uncountable suprema appearing in the definition of the integral. -/
theorem outer_fst (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel Ω Ξ)
    [IsMarkovKernel K] (A : Set Ω) : (P ⊗ₘ K) (Prod.fst ⁻¹' A) = P A := by
  let E := toMeasurable (P ⊗ₘ K) (Prod.fst ⁻¹' A)
  have he : MeasurableSet E := measurableSet_toMeasurable _ _
  have hsub : Prod.fst ⁻¹' A ⊆ E := subset_toMeasurable _ _
  apply le_antisymm
  · calc
      _ ≤ (P ⊗ₘ K) (Prod.fst ⁻¹' toMeasurable P A) :=
        measure_mono (preimage_mono (subset_toMeasurable _ _))
      _ = P A := by
        have hh := congrArg (fun μ : Measure Ω => μ (toMeasurable P A)) (Measure.fst_compProd P K)
        simpa only [Measure.fst,Measure.map_apply measurable_fst (measurableSet_toMeasurable _ _),
          measure_toMeasurable] using hh
  · let B := {ω | K ω (Prod.mk ω ⁻¹' E) = 1}
    have hb : MeasurableSet B :=
      measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left he) measurable_const
    have hab : A ⊆ B := by
      intro ω hw
      have h : Prod.mk ω ⁻¹' E = univ := eq_univ_of_forall fun x =>
        hsub (show (ω,x) ∈ Prod.fst ⁻¹' A from hw)
      change K ω (Prod.mk ω ⁻¹' E) = 1
      rw [h,measure_univ]
    calc
      P A ≤ P B := measure_mono hab
      _ = ∫⁻ ω, B.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
        rw [lintegral_indicator hb,setLIntegral_const,one_mul]
      _ ≤ (P ⊗ₘ K) E := by
        rw [Measure.compProd_apply he]
        apply lintegral_mono
        intro ω
        by_cases hw : ω ∈ B
        · rw [indicator_of_mem hw]
          exact (show K ω (Prod.mk ω ⁻¹' E) = 1 from hw).ge
        · rw [indicator_of_notMem hw]
          exact bot_le
      _ = _ := measure_toMeasurable _

theorem ae_fst_iff (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel Ω Ξ)
    [IsMarkovKernel K] (R : Ω → Prop) :
    (∀ᵐ p ∂P ⊗ₘ K, R p.1) ↔ ∀ᵐ ω ∂P, R ω := by
  rw [ae_iff,ae_iff]
  exact eq_iff_eq_cancel_right.mpr (outer_fst P K {ω | ¬ R ω})

def UCP {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : ℕ → E → ℝ≥0 → ℝ) (x : E → ℝ≥0 → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => μ {ω | ∃ t ≤ T, ε < |f n ω t - x ω t|}) atTop (𝓝 0)

/-- Every level, both directions, on the same initial space. -/
theorem ucp_fst_iff {f : ℕ → Ω → ℝ≥0 → ℝ} {g : ℕ → Ω × Ξ → ℝ≥0 → ℝ}
    {x : Ω → ℝ≥0 → ℝ} {y : Ω × Ξ → ℝ≥0 → ℝ}
    (hf : ∀ n, ∀ᵐ p ∂P ⊗ₘ K, ∀ t, g n p t = f n p.1 t)
    (hx : ∀ᵐ p ∂P ⊗ₘ K, ∀ t, y p t = x p.1 t) :
    UCP (P ⊗ₘ K) g y ↔ UCP P f x := by
  have he (T : ℝ≥0) (ε : ℝ) (n : ℕ) :
      (P ⊗ₘ K) {p | ∃ t ≤ T, ε < |g n p t - y p t|} =
        P {ω | ∃ t ≤ T, ε < |f n ω t - x ω t|} := by
    rw [← outer_fst P K]
    apply measure_congr
    filter_upwards [hf n,hx] with p ha hb
    simp only [mem_ofPred_eq,mem_preimage,ha,hb]
  unfold UCP
  simp only [he]

omit [IsProbabilityMeasure P] in
/-- This version also applies to the completed auxiliary law, since
completion does not change the outer measure of any set. -/
theorem pull_iff {E : Type*} [MeasurableSpace E] {Q : Measure E}
    {π : E → Ω} (law : ∀ A : Set Ω, Q (π ⁻¹' A) = P A)
    {f : ℕ → Ω → ℝ≥0 → ℝ} {g : ℕ → E → ℝ≥0 → ℝ}
    {x : Ω → ℝ≥0 → ℝ} {y : E → ℝ≥0 → ℝ}
    (hf : ∀ n, ∀ᵐ p ∂Q, ∀ t, g n p t = f n (π p) t)
    (hx : ∀ᵐ p ∂Q, ∀ t, y p t = x (π p) t) :
    UCP Q g y ↔ UCP P f x := by
  have he (T : ℝ≥0) (ε : ℝ) (n : ℕ) :
      Q {p | ∃ t ≤ T, ε < |g n p t - y p t|} =
        P {ω | ∃ t ≤ T, ε < |f n ω t - x ω t|} := by
    rw [← law]
    apply measure_congr
    filter_upwards [hf n,hx] with p ha hb
    simp only [mem_ofPred_eq,mem_preimage,ha,hb]
  unfold UCP
  simp only [he]

def active (C : Set ℝ) : Set RawPoint :=
  {p | 0 < p.1 ∧ p.2.1 ∈ C ∧ 0 < p.2.2}
def erase (p : RawPoint) : TM := (p.1,p.2.2)
def project (C : Set ℝ) (ν : Measure RawPoint) := (ν.restrict (active C)).map erase
def times (x : Trace) := {t : ℝ≥0 | 0 < t ∧ 0 < dj x t}
def points (x : Trace) : Measure TM :=
  Measure.sum fun t : times x => Measure.dirac (t.val,dj x t.val)

lemma erase_meas : Measurable erase := measurable_fst.prodMk measurable_snd.snd
lemma active_meas {C : Set ℝ} (hc : MeasurableSet C) : MeasurableSet (active C) := by
  unfold active
  simp only [ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurable_snd.fst hc).inter (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd.snd))

/-- Forget precisely the position inside C, without assuming the mark can
be obtained from the path. Only (time, jump size) is a function of x. -/
theorem jump_projection {ν : Measure RawPoint} [SFinite ν] {C : Set ℝ} {x : Trace}
    (h : SimpleInput ν) (hj : JumpLaw ν (siteField C) x) :
    project C ν = points x := by
  have pick (t : times x) : ∃ p : RawPoint, ν {p} ≠ 0 ∧ p ∈ active C ∧
      p.1 = t.val ∧ p.2.2 = dj x t.val := by
    have hp := t.property
    by_cases he : ∃ p : RawPoint, p.1 = t.val ∧ ν {p} ≠ 0
    · obtain ⟨p,ht,hn⟩ := he
      have hl := hj.atom p (ht.symm ▸ hp.1) hn
      rw [ht,siteField] at hl
      split at hl
      · next ha => exact ⟨p,hn,ha,ht,hl.symm⟩
      · exact (hp.2.ne' hl).elim
    · exact (hp.2.ne' (hj.empty t.val hp.1 (fun p ht => by_contra fun hn => he ⟨p,ht,hn⟩))).elim
  choose p hn ha ht hz using pick
  have hi : Function.Injective p := by
    intro i j he
    exact Subtype.ext ((ht i).symm.trans ((congrArg Prod.fst he).trans (ht j)))
  have dis : Pairwise (fun i j => Disjoint ({p i} : Set RawPoint) {p j}) :=
    fun _ _ hne => disjoint_singleton.mpr (hi.ne hne)
  have hu (t) : ν {p t} = 1 := h.unit _ (ha t).1 (hn t)
  have ct : (univ : Set (times x)).Countable := by
    apply (Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
      (As := fun t => {p t}) (fun _ => measurableSet_singleton _) dis).mono
    exact fun t _ => by simp [hu]
  have : Countable (times x) := countable_univ_iff.mp ct
  ext A hA
  rw [project,Measure.map_apply erase_meas hA,Measure.restrict_apply (erase_meas hA),
    points,Measure.sum_apply _ hA]
  let B (t : times x) := ({p t} : Set RawPoint) ∩ (erase ⁻¹' A)
  have ex : (erase ⁻¹' A ∩ active C) =ᵐ[ν] ⋃ t, B t := by
    filter_upwards [h.support] with q hq
    constructor
    · rintro ⟨he,hc⟩
      have eq := hj.atom q hc.1 hq
      change 0 < q.1 ∧ q.2.1 ∈ C ∧ 0 < q.2.2 at hc
      rw [siteField,ite_eq_left hc] at eq
      let t : times x := ⟨q.1,hc.1,eq.symm ▸ hc.2.2⟩
      have same : q = p t := h.unique _ _ hq (hn t) (ht t).symm
      exact mem_iUnion.mpr ⟨t,same,he⟩
    · intro he
      obtain ⟨t,ht',hm⟩ := mem_iUnion.mp he
      exact ⟨hm,(show q = p t from ht').symm ▸ ha t⟩
  have dp : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun _ _ hne => (dis hne).mono inter_subset_left inter_subset_left
  have mb (t) : MeasurableSet (B t) := (measurableSet_singleton _).inter (erase_meas hA)
  rw [measure_congr ex,measure_iUnion dp mb]
  apply tsum_congr
  intro t
  have eq : erase (p t) = (t.val,dj x t.val) := Prod.ext (ht t) (hz t)
  rw [Measure.dirac_apply' _ hA,← eq]
  by_cases he : erase (p t) ∈ A
  · rw [indicator_of_mem he,show B t = {p t} from inter_eq_self_of_subset_left
      (singleton_subset_iff.mpr he),hu]
    rfl
  · have empty : B t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact he ((show q = p t from hq.1) ▸ (show erase q ∈ A from hq.2))
    rw [indicator_of_notMem he,empty,measure_empty]

abbrev timeLaw : Measure ℝ≥0 := (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)
local instance timeSigma : SigmaFinite timeLaw :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

def strata (α : Unified.Stable.Index) (n : ℕ) : Set TM :=
  spanningSets timeLaw n ×ˢ spanningSets (marks α) n

def prism (α : Unified.Stable.Index) {C : Set ℝ} (hc : MeasurableSet C)
    (hf : volume C ≠ ∞) (n : ℕ) : Window α where
  carrier := (spanningSets timeLaw n ×ˢ C ×ˢ spanningSets (marks α) n) ∪
    (spanningSets (intensity α) n \ (univ ×ˢ C ×ˢ (univ : Set ℝ)))
  measurable := ((measurableSet_spanningSets _ _).prod
    (hc.prod (measurableSet_spanningSets _ _))).union
    ((measurableSet_spanningSets _ _).diff (MeasurableSet.univ.prod (hc.prod MeasurableSet.univ)))
  finite := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_,?_⟩) (measure_union_le ..)
    · rw [intensity_rectangle]
      exact (ENNReal.mul_lt_top (measure_spanningSets_lt_top timeLaw n)
        (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hf) (measure_spanningSets_lt_top _ _))).ne
    · exact ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono sdiff_subset)

lemma eventual_span {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] (p : E) :
    ∀ᶠ n in atTop, p ∈ spanningSets ν n := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets ν n by simp)
  exact (eventually_ge_atTop k).mono fun _ hn => monotone_spanningSets _ hn hk

lemma prism_covers (α : Unified.Stable.Index) {C : Set ℝ} (hc : MeasurableSet C)
    (hf : volume C ≠ ∞) (p : Point) : ∀ᶠ n in atTop, p ∈ (prism α hc hf n).carrier := by
  filter_upwards [eventual_span timeLaw p.1,eventual_span (marks α) p.2.2,
    eventual_span (intensity α) p] with n h₁ h₂ h₃
  by_cases h : p.2.1 ∈ C
  · exact Or.inl ⟨h₁,h,h₂⟩
  · exact Or.inr ⟨h₃,fun k => h k.2.1⟩

def place (C : Set ℝ) (h : TM → ℝ) (p : RawPoint) :=
  if p ∈ active C then h (erase p) else 0
def level (α : Unified.Stable.Index) (n : ℕ) (h : TM → ℝ) (q : TM) :=
  (strata α n).indicator (fun z => clipMark n (h z)) q
def cutInt (α : Unified.Stable.Index) (n : ℕ) (h : TM → ℝ) (t : ℝ≥0) (ν : Measure TM) :=
  ∫ q in {q : TM | q.1 ≤ t}, level α n h q ∂ν

lemma projected_integral (α : Unified.Stable.Index) {C : Set ℝ} (hc : MeasurableSet C)
    (hf : volume C ≠ ∞) {h : TM → ℝ} (hm : Measurable h) (n : ℕ)
    (ν : Measure RawPoint) (t : ℝ≥0) :
    cutInt α n h t (project C ν) =
      ∫ p in {p : Point | p.1 ≤ t},
        (prism α hc hf n).carrier.indicator (fun z => clipMark n (place C h z)) p ∂ν := by
  have hl : Measurable (level α n h) :=
    (Measurable.max measurable_const (Measurable.min measurable_const hm)).indicator
      ((measurableSet_spanningSets _ _).prod (measurableSet_spanningSets _ _))
  have mt : MeasurableSet {q : TM | q.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  have mt' : MeasurableSet {p : Point | p.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  rw [cutInt,project,← integral_indicator mt,
    integral_map erase_meas.aemeasurable (hl.indicator mt).aestronglyMeasurable,
    ← integral_indicator (active_meas hc), ← integral_indicator mt']
  apply integral_congr_ae
  filter_upwards with p
  have z0 : clipMark n 0 = 0 := by
    rw [clipMark,min_eq_right (Nat.cast_nonneg n),max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg n))]
  by_cases ha : p ∈ active C
  · have hsame : p ∈ (prism α hc hf n).carrier ↔ erase p ∈ strata α n := by
      constructor
      · rintro (hp|hp)
        · exact ⟨hp.1,hp.2.2⟩
        · exact (hp.2 ⟨mem_univ _,ha.2.1,mem_univ _⟩).elim
      · intro hp
        exact Or.inl ⟨hp.1,ha.2.1,hp.2⟩
    simp only [indicator,level,place,ha,ite_true,hsame,mem_ofPred_eq]
    rfl
  · simp only [indicator,place,ha,ite_false,z0,ite_self]

def primitiveCell (α : Unified.Stable.Index) (C : Set ℝ) (x : Trace)
    (h : TM → ℝ) (n : ℕ) (t : ℝ≥0) :=
  cutInt α n h t (points x) - cutInt α n h t (project C (intensity α))

variable {E : Type*} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mE} {α : Unified.Stable.Index}
    {N : MarkedPRM α Q F} {C : Set ℝ} {π : E → Ω}
    {x : Ω → Trace} {h : Ω → TM → ℝ} {g : E × Point → ℝ}

def cellApproximants (α : Unified.Stable.Index) (C : Set ℝ) (x : Ω → Trace)
    (h : Ω → TM → ℝ) (n : ℕ) (ω : Ω) := primitiveCell α C (x ω) (h ω) n

omit [MeasurableSpace Ω] in
/-- The extension and the original cell give the same raw compensated
integral at every finite clipping level and every real query time. -/
theorem level_eq (hc : MeasurableSet C) (hf : volume C ≠ ∞)
    (hj : ∀ᵐ p ∂Q, project C (N.N p) = points (x (π p)))
    (hm : ∀ᵐ ω ∂Q, Measurable (h (π ω)))
    (hg : ∀ᵐ p ∂Q, ∀ q, g (p,q) = place C (h (π p)) q)
    (n : ℕ) :
    ∀ᵐ p ∂Q, ∀ t, N.value (trunc (prism α hc hf) Nat.cast g n) t p =
      cellApproximants α C x h n (π p) t := by
  filter_upwards [hj,hm,hg] with p hp hm' he t
  rw [cellApproximants,primitiveCell,← hp,
    projected_integral α hc hf hm' n (N.N p) t,
    projected_integral α hc hf hm' n (intensity α) t]
  simp only [MarkedPRM.value,raw,trunc,he,clipMark]

omit [IsProbabilityMeasure P] in
/-- Equivalence with the project's full primitive, with no change of
integrand and no subsequence in the convergence conclusion. -/
theorem full_primitive_iff (hc : MeasurableSet C) (hf : volume C ≠ ∞)
    (law : ∀ A : Set Ω, Q (π ⁻¹' A) = P A)
    (hj : ∀ᵐ p ∂Q, project C (N.N p) = points (x (π p)))
    (hm : ∀ᵐ ω ∂Q, Measurable (h (π ω)))
    (hg : ∀ᵐ p ∂Q, ∀ q, g (p,q) = place C (h (π p)) q)
    (hp : MarkedPredictable F g) (hb : LocalCost α Q g)
    {I : ℝ≥0 → E → ℝ} {J : Ω → Trace} (hi : ∀ᵐ p ∂Q, ∀ t, I t p = J (π p) t) :
    Unified.Stable.IsIntegral N (fun p q => g (p,q)) I ↔
      UCP P (cellApproximants α C x h) J := by
  have ha := trunc_approx hp (prism α hc hf) (prism_covers α hc hf)
    Nat.cast (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
  rw [← N.approx_iff hb hp ha I]
  exact pull_iff (y := fun p t => I t p) (g := fun n p t =>
    N.value (trunc (prism α hc hf) Nat.cast g n) t p) law
    (level_eq hc hf hj hm hg) hi

omit [IsProbabilityMeasure P] in
theorem compensated_cell_iff [F.IsComplete Q] [F.IsRightContinuous]
    (hc : MeasurableSet C) (hf : volume C ≠ ∞)
    (law : ∀ A : Set Ω, Q (π ⁻¹' A) = P A)
    (hj : ∀ᵐ p ∂Q, project C (N.N p) = points (x (π p)))
    (hm : ∀ᵐ ω ∂Q, Measurable (h (π ω)))
    (hg : ∀ᵐ p ∂Q, ∀ q, g (p,q) = place C (h (π p)) q)
    (hp : MarkedPredictable F g) (hb : LocalCost α Q g)
    {I : ℝ≥0 → E → ℝ} {J : Ω → Trace} (hi : ∀ᵐ p ∂Q, ∀ t, I t p = J (π p) t) :
    Compensated N g I ↔ UCP P (cellApproximants α C x h) J := by
  rw [compensated_iff hp, and_iff_right hb]
  exact full_primitive_iff hc hf law hj hm hg hp hb hi

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma reflect_ae (law : ∀ A : Set Ω, Q (π ⁻¹' A) = P A) {R : Ω → Prop}
    (h : ∀ᵐ p ∂Q, R (π p)) : ∀ᵐ ω ∂P, R ω := by
  rw [ae_iff,← law]
  exact ae_iff.mp h

omit [IsProbabilityMeasure P] in
/-- Pick the limit from the original functions. There is only one null set
for the equality of entire paths. The final UCP assertion is for all n. -/
theorem ucp_descends (law : ∀ A : Set Ω, Q (π ⁻¹' A) = P A)
    {f : ℕ → Ω → Trace} {v : ℕ → E → Trace} {I : E → Trace}
    (he : ∀ n, ∀ᵐ p ∂Q, ∀ t, v n p t = f n (π p) t) (hi : UCP Q v I) :
    ∃ J : Ω → Trace, UCP P f J ∧ (∀ᵐ p ∂Q, I p = J (π p)) ∧
      ((∀ᵐ p ∂Q, IsCadlag (I p)) → ∀ᵐ ω ∂P, IsCadlag (J ω)) := by
  obtain ⟨j,_,hj⟩ := outer_diagonal (P := Q)
    (B := fun k n => {p | ∃ t ≤ (k:ℝ≥0), (1/2:ℝ)^k < |v n p t - I p t|})
    (fun k => hi k _ (by positivity))
  let J := fun ω t => limUnder atTop (fun k => f (j k) ω t)
  have path : ∀ᵐ p ∂Q, ∀ t, I p t = J (π p) t := by
    filter_upwards [hj,ae_all_iff.mpr he] with p ha hb t
    symm
    apply Tendsto.limUnder_eq
    apply tendsto_iff_dist_tendsto_zero.mpr
    obtain ⟨m,hm⟩ := exists_nat_ge t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [ha,eventually_ge_atTop m] with k hk hmk
    rw [Real.dist_eq,← hb]
    exact le_of_not_gt fun hgt => hk ⟨t,hm.trans (Nat.cast_le.mpr hmk),hgt⟩
  refine ⟨J,(pull_iff law he path).mp hi,path.mono fun _ h => funext h,?_⟩
  intro hc
  apply reflect_ae law
  filter_upwards [path,hc] with p he' hc'
  rwa [← funext he']

omit [IsProbabilityMeasure P] in
/-- Obtain the original-space integral from a genuine compensated
integral. No original-space version, selector or limiting assertion is given. -/
theorem integral_descends [F.IsComplete Q]
    (hc : MeasurableSet C) (hf : volume C ≠ ∞)
    (law : ∀ A : Set Ω, Q (π ⁻¹' A) = P A)
    (hj : ∀ᵐ p ∂Q, project C (N.N p) = points (x (π p)))
    (hm : ∀ᵐ ω ∂Q, Measurable (h (π ω)))
    (hg : ∀ᵐ p ∂Q, ∀ q, g (p,q) = place C (h (π p)) q)
    {I : ℝ≥0 → E → ℝ} (hi : Compensated N g I)
    (hcad : ∀ᵐ p ∂Q, IsCadlag (fun t => I t p)) :
    ∃ J : Ω → Trace, UCP P (cellApproximants α C x h) J ∧
      (∀ᵐ p ∂Q, ∀ t, I t p = J (π p) t) ∧ (∀ᵐ ω ∂P, IsCadlag (J ω)) := by
  have ha := trunc_approx hi.predictable (prism α hc hf) (prism_covers α hc hf)
    Nat.cast (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
  have conv := (N.approx_iff hi.localCost hi.predictable ha I).mpr hi.isIntegral
  obtain ⟨J,hj',he,hc'⟩ := ucp_descends (I := fun p t => I t p)
    (v := fun n p t => N.value (trunc (prism α hc hf) Nat.cast g n) t p) law
    (level_eq hc hf hj hm hg) conv
  exact ⟨J,hj',he.mono (fun _ h' t => congrFun h' t),hc' hcad⟩

#check outer_fst
#print axioms outer_fst
#check jump_projection
#print axioms jump_projection
#check projected_integral
#print axioms projected_integral
#check level_eq
#print axioms level_eq
#check full_primitive_iff
#print axioms full_primitive_iff
#check compensated_cell_iff
#print axioms compensated_cell_iff
#check ucp_descends
#print axioms ucp_descends
#check integral_descends
#print axioms integral_descends
end SHEUnified.G20Desc
end
