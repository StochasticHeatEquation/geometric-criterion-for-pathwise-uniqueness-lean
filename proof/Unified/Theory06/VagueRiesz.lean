import Unified.Theory06.VagueCompactness
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Port of the deterministic core of Geometry/RieszLimit.lean lines 11–123
at 24c8b2aab9421df18e512396f3e392377328c651. The two Lake roots are
separate. No random convergence or simultaneous coupling is used. -/

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal CompactlySupported
namespace Unified.Theory06.Vague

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

noncomputable def testConverges (Y : ℕ → Measure ℝ) (g : C_c(ℝ, ℝ)) : Prop :=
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


noncomputable def realVague (Y : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ g : C_c(ℝ, ℝ), Tendsto (fun n => ∫ x, g x ∂Y n) atTop (𝓝 (∫ x, g x ∂μ))

theorem representLimit (Y : ℕ → Measure ℝ) (fin : ∀ n, IsLocallyFiniteMeasure (Y n))
    (conv : ∀ g, testConverges Y g) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ realVague Y μ := by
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
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun g => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact hl g

end Unified.Theory06.Vague
