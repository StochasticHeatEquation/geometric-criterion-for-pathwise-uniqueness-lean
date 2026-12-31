import KilledLimits45
import KilledEntry45
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open RegularizedBounds (mass)
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Y Z : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0}
    {ξ : Ω → FiniteMeasure ℝ} {X : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {c u v : ℝ≥0 → Ω → ℝ → ℝ} {A : Calendar45} {R : Noise45 Ω}

namespace Grid45

/-- One simultaneous exceptional set for all paths. -/
def clean (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if IsCadlag (fun r => paths Y r ω) ∧ (∀ r, 0 ≤ paths Y r ω) then paths Y t ω else 0

omit m in
theorem clean_path (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    IsCadlag (fun r => clean Y r ω) ∧ ∀ r, 0 ≤ clean Y r ω := by
  classical
  by_cases h : IsCadlag (fun r => paths Y r ω) ∧ (∀ r, 0 ≤ paths Y r ω)
  · simpa only [clean,ite_eq_left h] using h
  simp only [clean,ite_eq_right h]
  exact ⟨IsCadlag.const,fun _ => le_rfl⟩

theorem clean_limit (h : Supermartingale Y F P) (hn : ∀ r ω, 0 ≤ Y r ω) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun s => Y s ω) (right t) (𝓝 (clean Y t ω)) := by
  filter_upwards [ae_paths h hn] with ω hw
  intro s
  simpa only [clean,ite_eq_left (And.intro hw.1 hw.2.2)] using hw.2.1 s

/-- Fatou gives the other inequality once the killed pairings have
given the pathwise lower bound. No uniform integrability assumption. -/
theorem agree (h : Supermartingale Y F P) (hn : ∀ r ω, 0 ≤ Y r ω)
    (hl : Y t ≤ᵐ[P] clean Y t) : Y t =ᵐ[P] clean Y t := by
  let f := fun r ω => ENNReal.ofReal (Y r ω)
  let g := fun ω => ENNReal.ofReal (clean Y t ω)
  have hm (r) : Measurable (f r) :=
    ENNReal.continuous_ofReal.measurable.comp ((h.stronglyMeasurable r).measurable.mono
      (F.le r) le_rfl)
  have he (r) : ∫⁻ ω, f r ω ∂P = ENNReal.ofReal (∫ ω, Y r ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (h.integrable r) (ae_of_all _ (hn r))).symm
  have hc : ∀ᵐ ω ∂P, Tendsto (fun s => f s ω) (right t) (𝓝 (g ω)) :=
    (clean_limit h hn).mono fun ω hw => ENNReal.tendsto_ofReal (hw t)
  have hg : AEMeasurable g P := aemeasurable_of_tendsto_metrizable_ae (right t)
    (fun r => (hm r).aemeasurable) hc
  have heq : f t =ᵐ[P] g := by
    refine ae_eq_of_ae_le_of_lintegral_le
      (hl.mono fun ω hh => ENNReal.ofReal_le_ofReal hh)
      (by rw [he]; exact ENNReal.ofReal_ne_top) hg ?_
    calc
      ∫⁻ ω, g ω ∂P = ∫⁻ ω, liminf (fun r => f r ω) (right t) ∂P :=
        lintegral_congr_ae (hc.mono fun _ hw => hw.liminf_eq.symm)
      _ ≤ liminf (fun r => ∫⁻ ω, f r ω ∂P) (right t) := lintegral_liminf_le hm
      _ ≤ ∫⁻ ω, f t ω ∂P := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        filter_upwards [eventually_mem_nhdsWithin] with r hr
        rw [he,he]
        apply ENNReal.ofReal_le_ofReal
        simpa only [setIntegral_univ] using
          (h.setIntegral_le (show t ≤ r from (show t < r from hr.2).le) MeasurableSet.univ)
  filter_upwards [heq] with ω hw
  exact (ENNReal.ofReal_eq_ofReal_iff (hn t ω) ((clean_path Y ω).2 t)).mp hw

omit [IsProbabilityMeasure P] in
theorem super_congr [F.IsComplete P] (h : Supermartingale Y F P)
    (he : ∀ r, Y r =ᵐ[P] Z r) : Supermartingale Z F P := by
  refine h.congr (fun r => Measurable.stronglyMeasurable ?_) he
  intro S hS
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    ((h.stronglyMeasurable r).measurable hS) ?_
  filter_upwards [he r] with ω hw
  simp only [mem_preimage,hw]

omit [IsProbabilityMeasure P] in
theorem dense_all {p : ℝ≥0 → Ω → Prop}
    (hp : ∀ r ≤ t, ∀ᵐ ω ∂P, p r ω) :
    ∀ᵐ ω ∂P, ∀ r ∈ denseTimes, r ≤ t → p r ω := by
  have hh : ∀ᵐ ω ∂P, ∀ n : ℕ, denseSeq ℝ≥0 n ≤ t → p (denseSeq ℝ≥0 n) ω := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases h : denseSeq ℝ≥0 n ≤ t
    · exact (hp _ h).mono fun ω hw _ => hw
    exact ae_of_all _ fun _ he => (h he).elim
  filter_upwards [hh] with ω hw
  rintro _ ⟨n,rfl⟩
  exact hw n

theorem from_right {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (s : ℝ≥0) :
    Tendsto z (right s) (𝓝 (z s)) :=
  (hz.isRightContinuous s).tendsto.mono_left (nhdsWithin_mono s inter_subset_right)

omit [IsProbabilityMeasure P] in
theorem common_le (hy : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω))
    (hz : ∀ᵐ ω ∂P, IsCadlag (fun s => Z s ω))
    (hle : ∀ s ≤ t, Y s ≤ᵐ[P] Z s) :
    ∀ᵐ ω ∂P, ∀ s ≤ t, Y s ω ≤ Z s ω := by
  filter_upwards [hy,hz,dense_all (p := fun s ω => Y s ω ≤ Z s ω) hle,hle t le_rfl]
    with ω h1 h2 h3 ht
  intro s hs
  rcases hs.eq_or_lt with rfl | hst
  · exact ht
  apply le_of_tendsto_of_tendsto (from_right h1 s) (from_right h2 s)
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds hst).filter_mono nhdsWithin_le_nhds] with r hr hrt
  exact h3 r hr.1 hrt.le

end Grid45
open Grid45

def regular45 (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (T : ℝ≥0) := clean (stoppedMass45 X T)

omit m in
theorem stopped_nonneg45 (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (T s : ℝ≥0) (ω : Ω) :
    0 ≤ stoppedMass45 X T s ω := NNReal.coe_nonneg _

omit m in
theorem pair_right45 {ω : Ω} (hx : ∀ᵐ x ∂(X t ω).toMeasure, (t,x) ∈ A.graph) :
    Tendsto (fun v => pair45 X (A.weight v) t ω) (right t) (𝓝 (mass X t ω)) := by
  change Tendsto _ _ (𝓝 ((X t ω).mass : ℝ))
  rw [← mass_eq45]
  unfold pair45 massRead
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun v =>
      ((A.weight_meas v).comp measurable_prodMk_left).aestronglyMeasurable)
    (Eventually.of_forall fun v => ae_of_all _ fun x => A.weight_bound v (t,x))
    (integrable_const _) ?_
  filter_upwards [hx] with x h
  exact (A.weight_right h).mono_left (nhdsWithin_mono t fun s hs => (show t < s from hs.2).le)

theorem Conclusion45.before (g : Conclusion45 P F A R T c u ξ X)
    {s : ℝ≥0} (hs : s < t) (ht : t ≤ T) :
    pair45 X (A.weight t) s ≤ᵐ[P] regular45 X T s := by
  obtain ⟨J,_,hJ⟩ := g.law t ht
  filter_upwards [hJ.version s hs.le,hJ.cadlag,
    dense_all (p := fun r ω => 0 ≤ plus45 ξ (A.weight t) J r ω ∧
      plus45 ξ (A.weight t) J r ω ≤ mass X r ω) hJ.earlier,
    clean_limit g.massSuper (stopped_nonneg45 X T)] with ω hv hj hd hc
  rw [← hv]
  have hst := hs
  apply le_of_tendsto_of_tendsto (from_right hj s) (hc s)
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds hst).filter_mono nhdsWithin_le_nhds] with r hr hrt
  rw [stoppedMass45,min_eq_left (hrt.le.trans ht)]
  exact (hd r hr.1 hrt.le).2

theorem Conclusion45.mass_agree (g : Conclusion45 P F A R T c u ξ X)
    (g0 : Assembled45 P F A R T c u ξ X) (s : ℝ≥0) :
    stoppedMass45 X T s =ᵐ[P] regular45 X T s := by
  by_cases h : s < T
  · refine agree g.massSuper (stopped_nonneg45 X T) ?_
    have hb : ∀ᵐ ω ∂P, ∀ t ∈ denseTimes, t ≤ T → s < t →
        pair45 X (A.weight t) s ω ≤ regular45 X T s ω := by
      refine dense_all (p := fun t ω => s < t →
        pair45 X (A.weight t) s ω ≤ regular45 X T s ω) ?_
      intro t ht
      by_cases hst : s < t
      · exact (g.before hst ht).mono fun ω hw _ => hw
      exact ae_of_all _ fun _ he => (hst he).elim
    filter_upwards [hb,g0.support s h.le] with ω hw hx
    rw [stoppedMass45,min_eq_left h.le]
    apply le_of_tendsto (pair_right45 (A := A) (X := X) (ω := ω) hx)
    filter_upwards [eventually_mem_nhdsWithin,
      (gt_mem_nhds h).filter_mono nhdsWithin_le_nhds] with t ht htT
    exact hw t ht.1 htT.le ht.2
  have hT := le_of_not_gt h
  filter_upwards [clean_limit g.massSuper (stopped_nonneg45 X T)] with ω hw
  refine tendsto_nhds_unique ?_ (hw s)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  simp only [stoppedMass45,min_eq_right hT,min_eq_right (hT.trans (show s < r from hr.2).le)]

structure Regular45 (P : Measure Ω) (F : Filtration ℝ≥0 m) (A : Calendar45)
    (R : Noise45 Ω) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop
    extends Conclusion45 P F A R T c u ξ X where
  massVersionSuper : Supermartingale (regular45 X T) F P
  version : ∀ s ≤ T, mass X s =ᵐ[P] regular45 X T s
  nonneg : ∀ ω s, 0 ≤ regular45 X T s ω
  cadlag : ∀ ω, IsCadlag (fun s => regular45 X T s ω)
  simultaneous : ∀ t ≤ T, ∃ J, R (integrand45 t c u (A.weight t)) J ∧
    Terminal45 P F ξ X t (A.weight t) J ∧
    ∀ᵐ ω ∂P, plus45 ξ (A.weight t) J t ω = regular45 X T t ω ∧
      ∀ s ≤ t, 0 ≤ plus45 ξ (A.weight t) J s ω ∧
        plus45 ξ (A.weight t) J s ω ≤ regular45 X T s ω

theorem Conclusion45.regular [F.IsComplete P] (g : Conclusion45 P F A R T c u ξ X)
    (g0 : Assembled45 P F A R T c u ξ X) : Regular45 P F A R T c u ξ X := by
  have he (s : ℝ≥0) (hs : s ≤ T) : mass X s =ᵐ[P] regular45 X T s := by
    simpa only [stoppedMass45,min_eq_left hs] using g.mass_agree g0 s
  have hcp : ∀ ω, IsCadlag (fun s => regular45 X T s ω) :=
    fun ω => (clean_path _ ω).1
  refine ⟨g,super_congr g.massSuper (g.mass_agree g0),he,fun ω => (clean_path _ ω).2,hcp,?_⟩
  intro t ht
  obtain ⟨J,hR,hJ⟩ := g.law t ht
  have hlo := common_le (Y := fun _ _ => 0) (Z := plus45 ξ (A.weight t) J)
    (t := t) (ae_of_all _ fun _ => IsCadlag.const) hJ.cadlag
    (fun s hs => (hJ.earlier s hs).mono fun ω hw => hw.1)
  have hhi := common_le (t := t) (Y := plus45 ξ (A.weight t) J) (Z := regular45 X T)
    hJ.cadlag (ae_of_all _ hcp) (fun s hs => by
      filter_upwards [hJ.earlier s hs,he s (hs.trans ht)] with ω hw hw'
      exact hw.2.trans hw'.le)
  refine ⟨J,hR,hJ,?_⟩
  filter_upwards [hJ.terminal,he t ht,hlo,hhi] with ω h1 h2 h3 h4
  exact ⟨h1.trans h2,fun s hs => ⟨h3 s hs,h4 s hs⟩⟩

omit [IsProbabilityMeasure P] in
theorem Regular45.conditional45 (g : Regular45 P F A R T c u ξ X)
    {s : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T) :
    P[regular45 X T t | F s] =ᵐ[P] pair45 X (A.weight t) s := by
  obtain ⟨_,_,h⟩ := g.law t ht
  exact (condExp_congr_ae (g.version t ht).symm).trans (h.conditional s hs)

omit [IsProbabilityMeasure P] in
theorem Regular45.below (g : Regular45 P F A R T c u ξ X)
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) (ho : ∀ s ≤ T, mass X s ≤ᵐ[P] Y s) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, regular45 X T s ω ≤ Y s ω := by
  refine common_le (ae_of_all _ g.cadlag) hy ?_
  intro s hs
  filter_upwards [g.version s hs,ho s hs] with ω he hh
  exact he.symm.le.trans hh

open Unified.Stable (Index MarkedPRM)
variable [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {W : WhiteNoise P F}

theorem stable_regular45 (g : Assembled45 P F A (stable45 D) T c u ξ X)
    (p : PredictableField F c) (q : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    Regular45 P F A (stable45 D) T c u ξ X :=
  (stable_killed45 g p q hi ho hr).regular g

theorem white_regular45 (g : Assembled45 P F A (WhiteRead45 W) T c u ξ X)
    (p : PredictableField F c) (q : PredictableField F u)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    Regular45 P F A (WhiteRead45 W) T c u ξ X :=
  (white_killed45 g p q hi ho hr).regular g

end Unified.Theory10.Window
