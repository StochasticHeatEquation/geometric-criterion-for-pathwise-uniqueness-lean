import Unified.Theory15.Vague
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/- Adapted from 24c8b2aa, CriticalGeometry.RieszLimit.
Construct a measurable locally finite measure from almost sure convergence
on individual compact tests. There is no assumed simultaneous convergence. -/

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal CompactlySupported
noncomputable section
namespace Unified.Theory15

theorem compactBox (g : C_c(ℝ, ℝ)) :
    ∃ n : ℕ, ∀ x ∉ Icc (-(n:ℝ)) n, g x = 0 := by
  obtain ⟨r,sub⟩ := g.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_gt r
  refine ⟨n,fun x hx => ?_⟩
  by_contra ne
  have h := sub (subset_tsupport g (Function.mem_support.mpr ne))
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
  exact hx (abs_le.mp (h.trans hn.le))

theorem denseTests (a b : ℝ) :
    ∃ D : Set C_c(ℝ, ℝ), D.Countable ∧
      ∀ g : C_c(ℝ, ℝ), (∀ x ∉ Icc a b, g x = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, (∀ x ∉ Icc a b, d x = 0) ∧ ∀ x, |g x - d x| ≤ ε := by
  let V := {g : C_c(ℝ, ℝ) // ∀ x ∉ Icc a b, g x = 0}
  let r (g : V) : C(↥(Icc a b), ℝ) :=
    ⟨fun x => g.val x, g.val.continuous.comp continuous_subtypeVal⟩
  obtain ⟨S,cs,ds⟩ := exists_countable_dense (range r)
  let pick (t : range r) : V := t.property.choose
  refine ⟨(fun t => (pick t).val) '' S,cs.image _,fun g hg ε he => ?_⟩
  let z : V := ⟨g,hg⟩
  obtain ⟨t,ht,d⟩ := ds.exists_dist_lt (⟨r z,mem_range_self z⟩ : range r) he
  refine ⟨(pick t).val,⟨t,ht,rfl⟩,(pick t).property,fun x => ?_⟩
  by_cases h : x ∈ Icc a b
  · change dist (r z) t.val < ε at d
    have q : r (pick t) = t.val := t.property.choose_spec
    rw [← q] at d
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := r z) (g := r (pick t)) ⟨x,h⟩).trans d.le
  · rw [hg x h,(pick t).property x h,sub_zero,abs_zero]
    exact he.le

theorem majorTest (a b : ℝ) :
    ∃ g : C_c(ℝ, ℝ), (∀ x, 0 ≤ g x) ∧ ∀ x ∈ Icc a b, g x = 1 := by
  obtain ⟨g,hg,_,cg,bg⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := a) (b := b)) isClosed_empty (disjoint_empty _)
  exact ⟨⟨g,cg⟩,fun x => (bg x).1,fun _ hx => hg hx⟩

theorem testDistance {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {a b ε : ℝ} (he : 0 < ε) (f g d : C_c(ℝ, ℝ))
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x ∈ Icc a b, f x = 1)
    (hg : ∀ x ∉ Icc a b, g x = 0) (hd : ∀ x ∉ Icc a b, d x = 0)
    (h : ∀ x, |g x - d x| ≤ ε) :
    dist (∫ x, g x ∂μ) (∫ x, d x ∂μ) ≤ ε * ∫ x, f x ∂μ := by
  rw [dist_eq_norm,← integral_sub g.integrable d.integrable,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (g.integrable.sub d.integrable).norm (f.integrable.const_mul _) fun x => ?_)
  simp only [Real.norm_eq_abs]
  by_cases q : x ∈ Icc a b
  · rw [hf' x q,mul_one]
    exact h x
  · rw [hg x q,hd x q,sub_zero,abs_zero]
    exact mul_nonneg he.le (hf x)

def testConverges (Y : ℕ → Measure ℝ) (g : C_c(ℝ, ℝ)) : Prop :=
  ∃ a : ℝ, Tendsto (fun n => ∫ x, g x ∂Y n) atTop (𝓝 a)

theorem countableTests :
    ∃ D : Set C_c(ℝ, ℝ), D.Countable ∧ ∀ Y : ℕ → Measure ℝ,
      (∀ n, IsLocallyFiniteMeasure (Y n)) →
      (∀ g ∈ D, testConverges Y g) → ∀ g, testConverges Y g := by
  choose S cs ds using fun n : ℕ => denseTests (-n) n
  choose f hf hf' using fun n : ℕ => majorTest (-n) n
  refine ⟨(⋃ n, S n) ∪ range f,(countable_iUnion cs).union (countable_range _),
    fun Y fin h g => ?_⟩
  obtain ⟨k,hg⟩ := compactBox g
  obtain ⟨a,ha⟩ := h (f k) (Or.inr (mem_range_self k))
  obtain ⟨C,hC⟩ := ha.bddAbove_range
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  let δ := ε / (4 * (|C| + 1))
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd,hd',hdg⟩ := ds k g hg δ pd
  obtain ⟨b,hb⟩ := h d (Or.inl (mem_iUnion.mpr ⟨k,hd⟩))
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq (ε/2) (by positivity)
  have u (n : ℕ) : dist (∫ x, g x ∂Y n) (∫ x, d x ∂Y n) ≤ ε/4 := by
    refine (testDistance pd (f k) g d (hf k) (hf' k) hg hd' hdg).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hC (mem_range_self n)).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) pd.le).trans_eq ?_
    unfold δ
    field_simp
  refine ⟨N,fun m hm n hn => ?_⟩
  have p := dist_triangle (∫ x, g x ∂Y m) (∫ x, d x ∂Y m) (∫ x, g x ∂Y n)
  have q := dist_triangle (∫ x, d x ∂Y m) (∫ x, d x ∂Y n) (∫ x, g x ∂Y n)
  rw [dist_comm (∫ x, d x ∂Y n)] at q
  linarith [u n,u m,hN m hm n hn]


def realVague (Y : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ g : C_c(ℝ, ℝ), Tendsto (fun n => ∫ x, g x ∂Y n) atTop (𝓝 (∫ x, g x ∂μ))

theorem realVague.unique {Y : ℕ → Measure ℝ} {μ ν : Measure ℝ}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (a : realVague Y μ) (b : realVague Y ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported (fun g => tendsto_nhds_unique (a g) (b g))

/-- Uniform control for the entire sequence, not only a random tail. -/
def LocalControl (Y : ℕ → Measure ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, Y n (Icc (-(k:ℝ)) k) ≤ C

theorem control_of_tests {Y : ℕ → Measure ℝ} (fin : ∀ n, IsLocallyFiniteMeasure (Y n))
    (conv : ∀ g, testConverges Y g) : LocalControl Y := by
  intro k
  let K := Icc (-(k:ℝ)) k
  obtain ⟨f,hf,one⟩ := majorTest (-k) k
  obtain ⟨_,t⟩ := conv f
  obtain ⟨C,bd⟩ := t.bddAbove_range
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top,fun n => ?_⟩
  have le : (Y n).real K ≤ ∫ x, f x ∂Y n := by
    rw [← integral_indicator_one measurableSet_Icc]
    have i : IntegrableOn (fun _ => (1:ℝ)) K (Y n) := continuous_const.integrableOn_Icc
    refine integral_mono (i.integrable_indicator measurableSet_Icc) f.integrable (fun x => ?_)
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,one x h]
      exact le_rfl
    · rw [indicator_of_notMem h]
      exact hf x
  have q := ENNReal.ofReal_le_ofReal (le.trans (bd (mem_range_self n)))
  rwa [measureReal_def,ENNReal.ofReal_toReal (isCompact_Icc.measure_lt_top.ne)] at q

theorem limit_functional (Y : ℕ → Measure ℝ) (fin : ∀ n, IsLocallyFiniteMeasure (Y n))
    (conv : ∀ g, testConverges Y g) :
    ∃ Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ,
      ∀ g : C_c(ℝ, ℝ), Tendsto (fun n => ∫ x, g x ∂Y n) atTop (𝓝 (Λ g)) := by
  unfold testConverges at conv
  choose l hl using conv
  have add (f g : C_c(ℝ, ℝ)) : l (f+g) = l f + l g := by
    refine tendsto_nhds_unique (hl _) (((hl f).add (hl g)).congr' (Eventually.of_forall fun n => ?_))
    exact (integral_add f.integrable g.integrable).symm
  have mul (r : ℝ) (f : C_c(ℝ, ℝ)) : l (r • f) = r • l f := by
    refine tendsto_nhds_unique (hl _) ((tendsto_const_nhds.smul (hl f)).congr'
      (Eventually.of_forall fun n => ?_))
    exact (integral_smul r f).symm
  let Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ := {
    toFun := l
    map_add' := add
    map_smul' := mul
    monotone' := fun f g le => le_of_tendsto_of_tendsto (hl f) (hl g)
      (Eventually.of_forall fun n => integral_mono f.integrable g.integrable (fun x => le x)) }
  exact ⟨Λ,hl⟩

theorem representLimit (Y : ℕ → Measure ℝ) (fin : ∀ n, IsLocallyFiniteMeasure (Y n))
    (conv : ∀ g, testConverges Y g) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ realVague Y μ := by
  obtain ⟨Λ,hl⟩ := limit_functional Y fin conv
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun g => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact hl g

theorem vagueOfReal {Y : ℕ → Measure ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (fin : ∀ n, IsLocallyFiniteMeasure (Y n)) (v : realVague Y μ) : CompactLimit Y μ := by
  intro f cf a b z
  let g : C_c(ℝ, ℝ) := ⟨⟨fun x => f x,NNReal.continuous_coe.comp cf⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      (fun x h => by
        by_contra hx
        exact (Function.mem_support.mp h) (by simp [z x hx]))⟩
  have id (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
      (∫⁻ x, (f x : ℝ≥0∞) ∂ν) = ENNReal.ofReal (∫ x, g x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal g.integrable (ae_of_all _ fun x => (f x).coe_nonneg)]
    exact lintegral_congr fun x => ENNReal.ofReal_coe_nnreal.symm
  simp_rw [id]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (v g)


end Unified.Theory15
