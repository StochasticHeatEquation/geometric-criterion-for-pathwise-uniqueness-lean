import TwoCentre
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/- Construct a measurable locally finite measure from almost sure convergence
on individual compact tests. There is no assumed simultaneous convergence. -/

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal CompactlySupported
namespace CriticalGeometry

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

theorem vagueOfReal {Y : ℕ → Measure ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (fin : ∀ n, IsLocallyFiniteMeasure (Y n)) (v : realVague Y μ) : vagueOn Y μ := by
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


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → Measure ℝ}

/-- Compact evaluations are limits of powers of a single Urysohn function. -/
theorem measurableCompactEval (fin : ∀ w, IsLocallyFiniteMeasure (B w))
    (m : ∀ g : C_c(ℝ, ℝ), Measurable fun w => ∫ x, g x ∂B w)
    (K : Set ℝ) (hK : IsCompact K) : Measurable fun w => B w K := by
  obtain ⟨f,hf,_,cf,bf⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    hK hK.isClosed.isGδ isClosed_empty (disjoint_empty _)
  let g (n : ℕ) : C_c(ℝ, ℝ) := ⟨⟨fun x => f x * f x ^ n,by fun_prop⟩,
    cf.mul_right (f' := fun x => f x ^ n)⟩
  have cv (w) : Tendsto (fun n => ∫ x, g n x ∂B w) atTop (𝓝 ((B w).real K)) := by
    rw [← integral_indicator_one hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (g n).continuous.aestronglyMeasurable)
      (f.continuous.integrable_of_hasCompactSupport cf) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · change ‖f x * f x ^ n‖ ≤ f x
      have p := (bf x).1
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right p (pow_le_one₀ p (bf x).2)
    · by_cases hx : x ∈ K
      · have q : f x = 1 := by rwa [hf,mem_preimage,mem_singleton_iff] at hx
        simp [g,q,hx]
      · have q : f x ≠ 1 := by rwa [hf,mem_preimage,mem_singleton_iff] at hx
        rw [indicator_of_notMem hx]
        have p := tendsto_pow_atTop_nhds_zero_of_lt_one (bf x).1 (lt_of_le_of_ne (bf x).2 q)
        change Tendsto (fun n : ℕ => f x * f x ^ n) atTop (𝓝 0)
        simpa only [mul_zero] using p.const_mul (f x)
  have z := measurable_of_tendsto_metrizable (fun n => m (g n)) (tendsto_pi_nhds.mpr cv)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (hK.measure_lt_top.ne)] using z.ennreal_ofReal

/-- Finite restrictions allow complements inside the generating-class induction. -/
theorem measurableLocalMeasure (fin : ∀ w, IsLocallyFiniteMeasure (B w))
    (m : ∀ g : C_c(ℝ, ℝ), Measurable fun w => ∫ x, g x ∂B w) : Measurable B := by
  have restr (K : Set ℝ) (hK : IsCompact K) (S : Set ℝ) (hS : MeasurableSet S) :
      Measurable fun w => (B w).restrict K S := by
    let Y (w : Ω) := (B w).restrict K
    have closed (V : Set ℝ) (hV : IsClosed V) : Measurable fun w => Y w V := by
      simp only [Y,Measure.restrict_apply hV.measurableSet]
      exact measurableCompactEval fin m _ (hK.inter_left hV)
    refine MeasurableSpace.induction_on_inter
      (C := fun V _ => Measurable fun w => Y w V)
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (closed ∅ isClosed_empty) closed ?_ ?_ S hS
    · intro V hV ih
      have fs (w : Ω) : Y w V ≠ ∞ := by
        rw [show Y w = (B w).restrict K from rfl,Measure.restrict_apply hV]
        exact ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
      simp_rw [measure_compl hV (fs _)]
      exact (closed univ isClosed_univ).sub ih
    · intro V hd hv ih
      simp_rw [measure_iUnion hd hv]
      exact Measurable.tsum ih
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let K := CompactExhaustion.choice ℝ
  have mono : Monotone (fun n => S ∩ K n) := fun _ _ h => inter_subset_inter_right _ (K.subset h)
  have id (w) : B w S = ⨆ n, B w (S ∩ K n) := by
    rw [← mono.measure_iUnion,← inter_iUnion,K.iUnion_eq,inter_univ]
  simp_rw [id]
  exact Measurable.iSup fun n => by
    simpa only [Measure.restrict_apply hS] using restr _ (K.isCompact n) S hS

/-- The limiting measure is measurable for the chosen smaller sigma algebra.
The exceptional set is the complement of countably many convergence events. -/
theorem randomRiesz {m₀ : MeasurableSpace Ω} (Y : ℕ → Ω → Measure ℝ)
    (fin : ∀ w n, IsLocallyFiniteMeasure (Y n w))
    (m : ∀ g : C_c(ℝ, ℝ), ∀ n, Measurable[m₀] fun w => ∫ x, g x ∂Y n w)
    (conv : ∀ g, ∀ᵐ w ∂P, testConverges (fun n => Y n w) g) :
    ∃ B : Ω → Measure ℝ, Measurable[m₀] B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P, realVague (fun n => Y n w) (B w) ∧ vagueOn (fun n => Y n w) (B w) := by
  classical
  obtain ⟨D,cD,det⟩ := countableTests
  let N := (⋂ g ∈ D, {w | testConverges (fun n => Y n w) g})ᶜ
  have mN : MeasurableSet[m₀] N :=
    (MeasurableSet.biInter cD (fun g _ =>
      measurableSet_exists_tendsto (l := atTop) (m g))).compl
  have null : ∀ᵐ w ∂P, w ∉ N := by
    filter_upwards [(ae_ball_iff cD).mpr (fun g _ => conv g)] with w h
    exact notMem_compl_iff.mpr (mem_iInter₂.mpr h)
  have chooseB (w : Ω) : ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      (w ∈ N → μ = 0) ∧ (w ∉ N → realVague (fun n => Y n w) μ) := by
    by_cases h : w ∈ N
    · exact ⟨0,inferInstance,fun _ => rfl,fun a => (a h).elim⟩
    have ex : ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧ realVague (fun n => Y n w) μ :=
      representLimit _ (fin w) (det _ (fin w) (mem_iInter₂.mp (notMem_compl_iff.mp h)))
    obtain ⟨μ,i,v⟩ := ex
    exact ⟨μ,i,fun a => (h a).elim,fun _ => v⟩
  choose B f z v using chooseB
  refine ⟨B,@measurableLocalMeasure Ω m₀ B f ?_, f, ?_⟩
  · intro g
    refine measurable_of_tendsto_metrizable (fun n => (m g n).indicator mN.compl)
      (tendsto_pi_nhds.mpr fun w => ?_)
    by_cases h : w ∈ N
    · simp [h,z w h]
    · simpa only [indicator_of_mem (mem_compl h)] using v w h g
  · filter_upwards [null] with w h
    exact ⟨v w h,vagueOfReal (fin w) (v w h)⟩

end CriticalGeometry
