import SheTheorem.PredictableIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Vector-valued adaptation of the box restriction argument of
SheTheorem.PredictableIntegral. The scalar pi-system lemma is reused. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K2
open SheTheorem (HasIndicator)
variable {α : Type*} [m : MeasurableSpace α] {μ : Measure α} {B : Set α}
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
private def vectorMask (hB : MeasurableSet B) (g : Lp K 2 μ) : Lp K 2 μ :=
  ((Lp.memLp g).indicator hB.nullMeasurableSet).toLp (B.indicator g)

private theorem vectorMask_add (hB : MeasurableSet B) (g k : Lp K 2 μ) :
    vectorMask hB (g+k) = vectorMask hB g + vectorMask hB k := by
  apply Lp.ext
  filter_upwards [((Lp.memLp (g+k)).indicator hB.nullMeasurableSet).coeFn_toLp,
    Lp.coeFn_add g k, Lp.coeFn_add (vectorMask hB g) (vectorMask hB k),
    ((Lp.memLp g).indicator hB.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp k).indicator hB.nullMeasurableSet).coeFn_toLp] with x ha hab hc hg hk
  change vectorMask hB (g+k) x = _
  rw [hc]
  change _ = vectorMask hB g x + vectorMask hB k x
  unfold vectorMask
  rw [ha,hg,hk]
  by_cases hx : x ∈ B
  · simpa only [indicator_of_mem hx, Pi.add_apply] using hab
  · simp [hx]

private theorem continuous_vectorMask (hB : MeasurableSet B) :
    Continuous (vectorMask (μ := μ) (K:=K) hB) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro g k
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (vectorMask hB g) (vectorMask hB k), Lp.coeFn_sub g k,
    ((Lp.memLp g).indicator hB.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp k).indicator hB.nullMeasurableSet).coeFn_toLp] with x h1 h2 hg hk
  rw [h1,h2]
  change ‖vectorMask hB g x - vectorMask hB k x‖ ≤ _
  unfold vectorMask
  rw [hg,hk]
  by_cases hx : x ∈ B <;> simp [hx]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem boxed_vector {V : Submodule ℝ (Lp K 2 μ)}
    (hc : IsClosed (V : Set (Lp K 2 μ))) (hB : MeasurableSet B) {f : α → K}
    (hm : Measurable f) (hf : MemLp f 2 μ)
    (hi : ∀ S : Set K, MeasurableSet S → ∀ c : K, ∃ (ms : MeasurableSet (B ∩ f ⁻¹' S))
      (fs : μ (B ∩ f ⁻¹' S) ≠ ∞), indicatorConstLp 2 ms fs c ∈ V) :
    (hf.indicator hB.nullMeasurableSet).toLp _ ∈ V := by
  let ν := μ.map f
  have hp : MeasurePreserving f μ ν := ⟨hm,rfl⟩
  let T := Lp.compMeasurePreserving (p := 2) (E := K) f hp
  have hall (g : Lp K 2 ν) : vectorMask hB (T g) ∈ V := by
    apply Lp.induction (by norm_num) (fun k => vectorMask hB (T k) ∈ V) _ _ _ g
    · intro c S hs hfin
      obtain ⟨ms,fs,hsV⟩ := hi S hs c
      suffices hh : vectorMask hB (T (Lp.simpleFunc.indicatorConst 2 hs hfin.ne c)) =
          indicatorConstLp 2 ms fs c by rw [hh]; exact hsV
      dsimp only [T, Lp.simpleFunc.coe_indicatorConst]
      rw [Lp.indicatorConstLp_compMeasurePreserving]
      apply Lp.ext
      have hfin' : μ (f ⁻¹' S) ≠ ∞ := by rw [hp.measure_preimage hs.nullMeasurableSet]; exact hfin.ne
      let k := indicatorConstLp 2 (hs.preimage hm) hfin' c
      change vectorMask hB k =ᵐ[μ] _
      unfold vectorMask
      filter_upwards [((Lp.memLp k).indicator hB.nullMeasurableSet).coeFn_toLp,
        indicatorConstLp_coeFn (p := 2) (c := c) (hs := hs.preimage hm) (μ := μ) (hμs := hfin'),
        indicatorConstLp_coeFn (p := 2) (c := c) (hs := ms) (hμs := fs)] with x h1 h2 h3
      rw [h1,h3]
      by_cases hb : x ∈ B
      · rw [indicator_of_mem hb]
        change k x = _
        by_cases hx : x ∈ f ⁻¹' S
        · rw [indicator_of_mem (show x ∈ B ∩ f ⁻¹' S from ⟨hb,hx⟩)]
          exact h2.trans (indicator_of_mem hx _)
        · rw [indicator_of_notMem (show x ∉ B ∩ f ⁻¹' S from fun h => hx h.2)]
          exact h2.trans (indicator_of_notMem hx _)
      · simp [hb]
    · intro a b ha hb _ haV hbV
      rw [map_add, vectorMask_add]
      exact V.add_mem haV hbV
    · exact hc.preimage ((continuous_vectorMask hB).comp (Lp.isometry_compMeasurePreserving hp).continuous)
  have hid : MemLp id 2 ν := (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hm.aemeasurable).2 hf
  have he : vectorMask hB (T (hid.toLp id)) = (hf.indicator hB.nullMeasurableSet).toLp _ := by
    apply MemLp.toLp_congr
    exact hf.coeFn_toLp.indicator
  exact he ▸ hall _

def linePull (V : Submodule ℝ (Lp K 2 μ)) (c : K) : Submodule ℝ (Lp ℝ 2 μ) :=
  V.comap ((ContinuousLinearMap.toSpanSingleton ℝ c).compLpL 2 μ).toLinearMap

theorem linePull_closed {V : Submodule ℝ (Lp K 2 μ)}
    (hc : IsClosed (V : Set (Lp K 2 μ))) (c : K) :
    IsClosed (linePull V c : Set (Lp ℝ 2 μ)) :=
  hc.preimage ((ContinuousLinearMap.toSpanSingleton ℝ c).compLpL 2 μ).continuous

theorem linePull_indicator {V : Submodule ℝ (Lp K 2 μ)}
    (c : K) {S : Set α} (ms : MeasurableSet S) (fs : μ S ≠ ∞) :
    indicatorConstLp 2 ms fs (1:ℝ) ∈ linePull V c ↔ indicatorConstLp 2 ms fs c ∈ V := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ c
  have he : L.compLp (indicatorConstLp 2 ms fs (1:ℝ)) = indicatorConstLp 2 ms fs c := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp (indicatorConstLp 2 ms fs (1:ℝ)),
      indicatorConstLp_coeFn (p:=2) (hs:=ms) (hμs:=fs) (c:=(1:ℝ)),
      indicatorConstLp_coeFn (p:=2) (hs:=ms) (hμs:=fs) (c:=c)] with x hx h1 h2
    rw [hx,h1,h2]
    by_cases hx : x ∈ S <;> simp [hx,L]
  change L.compLp (indicatorConstLp 2 ms fs (1:ℝ)) ∈ V ↔ _
  rw [he]

end SHEUnified.K2

#check SHEUnified.K2.boxed_vector
#print axioms SHEUnified.K2.boxed_vector
#check SHEUnified.K2.linePull_closed
#print axioms SHEUnified.K2.linePull_closed
#check SHEUnified.K2.linePull_indicator
#print axioms SHEUnified.K2.linePull_indicator
