module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

/-! An alternative proof of conditional-field. Time is encoded by the
squared norm of an orthogonal projection, which is monotone even without
right continuity. All almost sure equalities are sectionwise. -/
noncomputable section
namespace Unified.Conditional

variable {Ω Z : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)

private theorem time_meas {f : Ω → ℝ} (hf : MemLp f 2 P) :
    StronglyMeasurable (fun t => condExpL1 (F.le t) P f) := by
  let X : ℝ≥0 → Lp ℝ 2 P := fun t => (condExpL2 ℝ ℝ (F.le t) (hf.toLp f)).val
  let Y := fun t => condExpL1 (F.le t) P f
  let e := fun t => ‖X t‖ ^ 2
  have iden (s t : ℝ≥0) (h : s ≤ t) : dist (X t) (X s) ^ 2 = e t - e s := by
    have hm : AEStronglyMeasurable[F s] (X s) P :=
      lpMeas.aestronglyMeasurable (condExpL2 ℝ ℝ (F.le s) (hf.toLp f))
    have hst : ⟪X t, X s⟫ = ⟪X s, X s⟫ :=
      (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (F.le t) (hf.toLp f) (X s)
        (hm.mono (F.mono h))).trans
        (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (F.le s) (hf.toLp f) (X s) hm).symm
    rw [dist_eq_norm, norm_sub_sq_real, hst, real_inner_self_eq_norm_sq]
    unfold e
    ring
  have mono : Monotone e := fun s t h => sub_nonneg.mp ((iden s t h) ▸ sq_nonneg _)
  have ae (t : ℝ≥0) : Y t =ᵐ[P] X t :=
    ((hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le t)).trans
      (condExp_ae_eq_condExpL1 (F.le t) f)).symm
  have bound (s t : ℝ≥0) : dist (Y s) (Y t) ^ 2 ≤ dist (e s) (e t) := by
    have h : dist (Y s) (Y t) ≤ dist (X s) (X t) := by
      rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      rw [eLpNorm_congr_ae (((Lp.coeFn_sub (Y s) (Y t)).trans
        ((ae s).sub (ae t))).trans (Lp.coeFn_sub (X s) (X t)).symm)]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
    rcases le_total s t with h'|h'
    · rw [dist_comm, iden s t h', dist_comm, Real.dist_eq]; exact le_abs_self _
    · rw [iden t s h', Real.dist_eq]; exact le_abs_self _
  choose r hr using fun a : range e => a.property
  have hc : Continuous (fun a : range e => Y (r a)) := by
    refine Metric.continuous_iff.mpr fun b ε hε => ⟨ε^2, by positivity, fun a ha => ?_⟩
    have h := bound (r a) (r b)
    rw [hr, hr] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (h.trans_lt ha)
  have eq : (fun t => condExpL1 (F.le t) P f) =
      (fun t => Y (r ⟨e t, mem_range_self t⟩)) := by
    funext t
    have h := bound t (r ⟨e t, mem_range_self t⟩)
    rw [hr, dist_self] at h
    apply dist_eq_zero.mp
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  rw [eq]
  exact hc.comp_stronglyMeasurable mono.measurable.subtype_mk.stronglyMeasurable

variable {θ : Z → ℝ≥0} (hθ : Measurable θ)
include hθ

private theorem rectangles (c : ℝ) (A : Set (Z × Ω)) (hA : MeasurableSet A) :
    StronglyMeasurable (fun z => condExpL1 (F.le (θ z)) P
      (fun ω => A.indicator (fun _ => c) (z, ω))) := by
  classical
  let g (B : Set (Z × Ω)) (z : Z) := fun ω => B.indicator (fun _ => c) (z, ω)
  let J (B : Set (Z × Ω)) (z : Z) := condExpL1 (F.le (θ z)) P (g B z)
  have hg {B : Set (Z × Ω)} (hB : MeasurableSet B) (z : Z) : Integrable (g B z) P :=
    (integrable_const c).indicator (measurable_prodMk_left hB)
  have zero : StronglyMeasurable (J ∅) := by
    simp [J, g, condExpL1_zero, ← Pi.zero_def]
    exact stronglyMeasurable_const
  have full : StronglyMeasurable (J univ) := by
    simpa [J, g, Function.comp_def] using (time_meas P F (memLp_const (p := 2) c)).comp_measurable hθ
  change StronglyMeasurable (J A)
  induction A, hA using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      (MeasurableSpace.isPiSystem_measurableSet.prod MeasurableSpace.isPiSystem_measurableSet) with
  | empty => exact zero
  | basic B hB =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hB
    have eq : J (s ×ˢ t) = s.indicator
        (fun z => condExpL1 (F.le (θ z)) P (t.indicator (fun _ => c))) := by
      funext z
      by_cases hz : z ∈ s
      · rw [indicator_of_mem hz]
        unfold J g
        congr 1
        funext ω
        simp [indicator, hz]
      · rw [indicator_of_notMem hz]
        simp [J, g, indicator, hz, ← Pi.zero_def, condExpL1_zero]
    rw [eq]
    exact ((time_meas P F ((memLp_const c).indicator (MeasurableSet.nullMeasurableSet ht))).comp_measurable hθ).indicator hs
  | compl B hB ih =>
    have eq : J Bᶜ = J univ - J B := by
      funext z
      simp only [J, Pi.sub_apply, ← condExpL1_sub (hg MeasurableSet.univ z) (hg hB z)]
      congr 1
      funext ω
      by_cases h : (z, ω) ∈ B <;> simp [g, h]
    rw [eq]
    exact full.sub ih
  | iUnion f hd hf ih =>
    let U (n : ℕ) := ⋃ i < n, f i
    have hu (n : ℕ) : MeasurableSet (U n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i
    have hu' (n : ℕ) : StronglyMeasurable (J (U n)) := by
      induction n with
      | zero => simpa [U] using zero
      | succ n hn =>
        have d : Disjoint (U n) (f n) :=
          disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun h => hd (ne_of_lt h)
        have eq : J (U (n + 1)) = J (U n) + J (f n) := by
          funext z
          simp only [J, Pi.add_apply, ← condExpL1_add (hg (hu n) z) (hg (hf n) z)]
          congr 1
          funext ω
          rw [show U (n + 1) = U n ∪ f n from Set.biUnion_lt_succ f n]
          simp [g, indicator_union_of_disjoint d]
        rw [eq]
        exact hn.add (ih n)
    refine stronglyMeasurable_of_tendsto atTop hu' (tendsto_pi_nhds.mpr fun z => ?_)
    refine tendsto_condExpL1_of_dominated_convergence (F.le (θ z))
      (fs := fun n => g (U n) z) (fun _ => ‖c‖) (fun n => (hg (hu n) z).1)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · by_cases h : (z, ω) ∈ U n <;> simp [g, h]
    · apply tendsto_const_nhds.congr'
      by_cases h : (z, ω) ∈ ⋃ i, f i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        filter_upwards [eventually_gt_atTop i] with n hn
        have hh : (z, ω) ∈ U n := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hn, hi⟩⟩
        simp [g, h, hh]
      · filter_upwards with n
        have hh : (z, ω) ∉ U n := by
          intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact h (mem_iUnion.mpr ⟨i, (mem_iUnion.mp hi).choose_spec⟩)
        simp [g, h, hh]

theorem sectionL1 {Y : Z → Ω → ℝ} (hY : Measurable (Function.uncurry Y))
    (hi : ∀ z, Integrable (Y z) P) :
    StronglyMeasurable (fun z => condExpL1 (F.le (θ z)) P (Y z)) := by
  have simple (s : SimpleFunc (Z × Ω) ℝ) :
      StronglyMeasurable (fun z => condExpL1 (F.le (θ z)) P (fun ω => s (z, ω))) := by
    induction s using SimpleFunc.induction with
    | const c hs =>
      simpa [SimpleFunc.piecewise, Set.piecewise, indicator] using rectangles P F hθ c _ hs
    | @add f g _ hf hg =>
      have int (q : SimpleFunc (Z × Ω) ℝ) (z : Z) : Integrable (fun ω => q (z, ω)) P :=
        (q.comp (Prod.mk z) measurable_prodMk_left).integrable_of_isFiniteMeasure
      convert hf.add hg using 1
      funext z
      exact condExpL1_add (int f z) (int g z)
  let s := SimpleFunc.approxOn _ hY univ 0 (mem_univ _)
  refine stronglyMeasurable_of_tendsto atTop (fun n => simple (s n))
    (tendsto_pi_nhds.mpr fun z => ?_)
  exact tendsto_condExpL1_of_dominated_convergence (F.le (θ z))
    (fs := fun n ω => s n (z, ω)) (fun ω => ‖Y z ω‖ + ‖Y z ω‖)
    (fun n => ((s n).measurable.comp measurable_prodMk_left).aestronglyMeasurable)
    ((hi z).norm.add (hi z).norm)
    (fun n => ae_of_all _ fun ω => SimpleFunc.norm_approxOn_zero_le hY (mem_univ _) (z, ω) n)
    (ae_of_all _ fun ω => SimpleFunc.tendsto_approxOn hY (mem_univ _)
      (subset_closure (mem_univ (Y z ω))))

omit hθ [IsProbabilityMeasure P] in
/-- A strong L¹ parametrization admits a joint representative. Choose
simple approximants at a summable accuracy separately at each parameter. -/
theorem jointVersion {X : Z → Lp ℝ 1 P} (hx : StronglyMeasurable X) :
    ∃ V : Z × Ω → ℝ, Measurable V ∧ ∀ z, (fun ω => V (z, ω)) =ᵐ[P] X z := by
  classical
  let D (n : ℕ) (z : Z) := dist (hx.approx n z) (X z)
  have close (k : ℕ) (z : Z) : ∃ n, D n z < (1/2 : ℝ)^k :=
    ((Metric.tendsto_nhds.mp (hx.tendsto_approx z)) _ (by positivity)).exists
  let A (k : ℕ) (z : Z) := hx.approx (Nat.find (close k z)) z
  have hm (n : ℕ) : Measurable (fun p : Z × Ω => hx.approx n p.1 p.2) := by
    borelize ↥(Lp ℝ 1 P)
    let s := hx.approx n
    let r : Z → s.range := fun z => ⟨s z, s.mem_range_self z⟩
    have hr : Measurable r := s.measurable.subtype_mk
    exact (stronglyMeasurable_uncurry_of_countable
      (u := fun i : s.range => (i.val : Ω → ℝ))
      (fun i => Lp.stronglyMeasurable i.val)).measurable.comp
        ((hr.comp measurable_fst).prodMk measurable_snd)
  have hA (k : ℕ) : Measurable (fun p : Z × Ω => A k p.1 p.2) := by
    apply Measurable.find (p := fun n (p : Z × Ω) => D n p.1 < (1/2 : ℝ)^k) hm _
      (fun p => close k p.1)
    exact fun n => measurableSet_lt (((hx.approx n).stronglyMeasurable.dist hx).measurable.comp
      measurable_fst) measurable_const
  refine ⟨fun p => limsup (fun k => A k p.1 p.2) atTop, Measurable.limsup hA, fun z => ?_⟩
  let d := fun k ω => edist (A k z ω) (X z ω)
  have hd (k : ℕ) : Measurable (d k) :=
    (Lp.stronglyMeasurable (A k z)).measurable.edist (Lp.stronglyMeasurable (X z)).measurable
  have fin : (∫⁻ ω, ∑' k, d k ω ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hd k).aemeasurable)]
    have bound (k : ℕ) : (∫⁻ ω, d k ω ∂P) ≤ (1/2 : ℝ≥0∞)^k := by
      have h : dist (A k z) (X z) < (1/2 : ℝ)^k := Nat.find_spec (close k z)
      have h' := ENNReal.ofReal_le_ofReal h.le
      rw [← edist_dist, eDist_eq_eNorm_sub, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _),
        eLpNorm_one_eq_lintegral_eNorm ((Lp.stronglyMeasurable _).sub
          (Lp.stronglyMeasurable _)).aestronglyMeasurable, ENNReal.ofReal_pow (by norm_num)] at h'
      simpa [d, eDist_eq_eNorm_sub, ENNReal.ofReal_div_of_pos] using h'
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (f := fun k => (∫⁻ ω, d k ω ∂P)) (g := fun k => (1/2 : ℝ≥0∞)^k) bound)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum hd) fin] with ω hω
  have ht : Tendsto (fun k => A k z ω) atTop (𝓝 (X z ω)) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [Function.comp_def, d, ← dist_edist] using h
  exact ht.limsup_eq

/-- Conditional-field, with arbitrary measurable parameters and even
without a right-continuity assumption on the filtration. -/
theorem conditionalField {Y : Z → Ω → ℝ} (hY : Measurable (Function.uncurry Y))
    (hi : ∀ z, Integrable (Y z) P) :
    ∃ V : Z × Ω → ℝ, Measurable V ∧ ∀ z, (fun ω => V (z, ω)) =ᵐ[P] P[Y z | F (θ z)] := by
  obtain ⟨V, hv, he⟩ := jointVersion P (sectionL1 P F hθ hY hi)
  exact ⟨V, hv, fun z => (he z).trans (condExp_ae_eq_condExpL1 (F.le (θ z)) (Y z)).symm⟩

end Unified.Conditional
#print axioms Unified.Conditional.conditionalField
