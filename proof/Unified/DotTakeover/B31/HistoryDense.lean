import Unified.DotTakeover.B31.HistoryDynamics
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! A countable set of smooth tests dense in both f and f''. The dense
family is chosen before disintegration, while the convergence subsequence
for its extension is chosen separately on each fibre. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open TopologicalSpace Metric

def Boxed (n : ℕ) := {j : Jet // ∀ x ∉ closedBall (0:ℝ) n, phi j x = 0 ∧ lap j x = 0}

theorem box_family (n : ℕ) :
    ∃ d : ℕ → Jet, ∀ f : Boxed n, ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x,
      dist (phi (d i) x) (phi f.val x) < ε ∧ dist (lap (d i) x) (lap f.val x) < ε := by
  by_cases h : Nonempty (Boxed n)
  · let R : Boxed n → C(↥(closedBall (0:ℝ) n),ℝ × ℝ) := fun f =>
      ⟨fun x => (phi f.val x.val,lap f.val x.val),
        ((phi f.val).continuous.prodMk (lap f.val).continuous).comp continuous_subtypeVal⟩
    letI : Nonempty (range R) := ⟨rangeFactorization R (Classical.choice h)⟩
    choose d hd using fun i => (denseSeq (range R) i).property
    refine ⟨fun i => (d i).val,?_⟩
    intro f ε he
    obtain ⟨i,hi⟩ := (denseRange_denseSeq (range R)).exists_dist_lt (rangeFactorization R f) he
    change dist (R f) (denseSeq (range R) i).val < ε at hi
    rw [← hd i,dist_comm] at hi
    refine ⟨i,fun x => ?_⟩
    by_cases hx : x ∈ closedBall (0:ℝ) n
    · have hh := (ContinuousMap.dist_apply_le_dist (f:=R (d i)) (g:=R f) ⟨x,hx⟩).trans_lt hi
      rw [Prod.dist_eq] at hh
      exact max_lt_iff.mp hh
    · rw [((d i).property x hx).1,((d i).property x hx).2,
        (f.property x hx).1,(f.property x hx).2,dist_self]
      exact ⟨he,he⟩
  exact ⟨fun _ => ⟨0,contDiff_const⟩,fun f => (h ⟨f⟩).elim⟩

structure Approaches (f : ℕ → ℝ →ᵇ ℝ) (g : ℝ →ᵇ ℝ) : Prop where
  bound : ∃ B : ℝ, ∀ n x, ‖f n x‖ ≤ B
  point : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

theorem approx_of_dist {f : ℕ → ℝ →ᵇ ℝ} {g : ℝ →ᵇ ℝ}
    (h : ∀ n x, dist (f n x) (g x) < e n) : Approaches f g := by
  refine ⟨⟨1 + ‖g‖,?_⟩,?_⟩
  · intro n x
    have h' : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [← dist_zero_right]
    exact (dist_triangle _ (g x) _).trans (add_le_add ((h n x).le.trans h')
      (by rw [dist_zero_right]; exact g.norm_coe_le_norm x))
  · intro x
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n x).le) e0)

def Dense (d : ℕ × ℕ → Jet) :=
  ∀ f : Jet, ∃ i : ℕ → ℕ × ℕ, Approaches (fun n => phi (d (i n))) (phi f) ∧
    Approaches (fun n => lap (d (i n))) (lap f)

theorem jet_family : ∃ d : ℕ × ℕ → Jet, Dense d := by
  choose d hd using box_family
  refine ⟨fun i => d i.1 i.2,?_⟩
  intro j
  obtain ⟨r,hr⟩ := j.val.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨s,hs⟩ := j.val.hasCompactSupport.deriv.deriv.isCompact.isBounded.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_gt (max r s)
  have hb : ∀ x ∉ closedBall (0:ℝ) n, phi j x = 0 ∧ lap j x = 0 := by
    intro x hx
    constructor
    · by_contra h
      exact hx (closedBall_subset_closedBall ((le_max_left r s).trans hn.le)
        (hr (subset_tsupport _ (show j.val x ≠ 0 from h))))
    · by_contra h
      exact hx (closedBall_subset_closedBall ((le_max_right r s).trans hn.le)
        (hs (subset_tsupport _ (show deriv (deriv j.val) x ≠ 0 from h))))
  choose i hi using fun k => hd n ⟨j,hb⟩ (e k) (epos k)
  exact ⟨fun k => (n,i k),approx_of_dist (fun k x => (hi k x).1),
    approx_of_dist (fun k x => (hi k x).2)⟩

variable {f : ℕ → ℝ →ᵇ ℝ} {g : ℝ →ᵇ ℝ} {t : ℝ}

theorem start_limit (hf : Approaches f g) (μ : FiniteMeasure ℝ) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨B,hB⟩ := hf.bound
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (f n).continuous.measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hB n)) (ae_of_all _ hf.point)

theorem weighted_limit (hf : Approaches f g) (x : Space) (ht : 0 ≤ t)
    {w : ℝ → ℝ} {A : ℝ} (hm : Measurable w) (hb : ∀ s ∈ Ioc 0 t, ‖w s‖ ≤ A) :
    Tendsto (fun n => ∫ s in Ioc 0 t, w s * pairing read (f n) x s)
      atTop (𝓝 (∫ s in Ioc 0 t, w s * pairing read g x s)) := by
  let k := fun z : ℝ × ℝ => realRead read x z * w z.1
  have hk : Integrable k (boxMeasure t) := by
    apply (coords.integrable x t ht).mul_bdd (c:=A) (hm.comp measurable_fst).aestronglyMeasurable
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
      fun z hz => hb z.1 hz
  let J := fun u : ℝ →ᵇ ℝ => ∫ z, k z * u z.2 ∂boxMeasure t
  have he (u : ℝ →ᵇ ℝ) : (∫ s in Ioc 0 t, w s * pairing read u x s) = J u := by
    have hi := hk.mul_bdd (u.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun z => u.norm_coe_le_norm z.2)
    change Integrable (fun z : ℝ × ℝ => k z * u z.2) (boxMeasure t) at hi
    have hprod : J u = ∫ s in Ioc (0:ℝ) t, ∫ y : ℝ, k (s,y) * u y := by
      unfold J
      unfold boxMeasure at hi ⊢
      exact integral_prod (fun z : ℝ × ℝ => k z * u z.2) hi
    rw [hprod]
    apply integral_congr_ae
    filter_upwards with s
    change w s * pairing read u x s = ∫ y : ℝ, k (s,y) * u y
    rw [pairing,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [k,realRead]
    ring
  simp_rw [he]
  obtain ⟨B,hB⟩ := hf.bound
  unfold J
  apply tendsto_integral_of_dominated_convergence (fun z => ‖k z‖ * B)
  · exact fun n => hk.aestronglyMeasurable.mul
      ((f n).continuous.measurable.comp measurable_snd).aestronglyMeasurable
  · exact hk.norm.mul_const _
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB n _) (norm_nonneg _)
  · exact ae_of_all _ fun z => (hf.point z.2).const_mul (k z)

theorem primitive_formula (j : Jet) {q : ℚ} (hq : 0 < (q:ℝ)) (x : Space) :
    primitive j q x =
      (∫ s in Ioc (0:ℝ) (q:ℝ), (1:ℝ) * pairing read (phi j) x s) -
      1/2 * (∫ s in Ioc (0:ℝ) (q:ℝ), ((q:ℝ)-s) * pairing read (lap j) x s) := by
  simp only [primitive,one_mul,intervalIntegral.integral_of_le hq.le,driftResidual]
  rw [integral_sub (pair_int coords.toL1Read hq.le _ x)
    (Integrable.const_mul (primitive_int coords.toL1Read hq.le _ x).1 _),
    integral_const_mul,(primitive_int coords.toL1Read hq.le _ x).2]

theorem residual_limit {j : Jet} {u : ℕ → Jet}
    (hf : Approaches (fun n => phi (u n)) (phi j))
    (hg : Approaches (fun n => lap (u n)) (lap j))
    (μ : FiniteMeasure ℝ) {q : ℚ} (hq : 0 < (q:ℝ)) (x : Space) :
    Tendsto (fun n => primitive (u n) q x - startTerm (u n) q μ) atTop
      (𝓝 (primitive j q x - startTerm j q μ)) := by
  simp_rw [fun f => primitive_formula f hq x,startTerm]
  have h₁ := weighted_limit hf x hq.le (w:=fun _ => 1) measurable_const (fun _ _ => le_rfl)
  have h₂ := weighted_limit hg x hq.le (w:=fun s => (q:ℝ)-s) (A:=(q:ℝ))
    (by fun_prop) (fun s hs => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      exact sub_le_self _ hs.1.le)
  exact (h₁.sub (h₂.const_mul _)).sub ((start_limit hf μ).const_mul _)

end SHEUnified.Group11.Fibre
