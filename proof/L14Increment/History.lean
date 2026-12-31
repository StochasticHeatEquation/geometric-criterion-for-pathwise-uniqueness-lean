import L14Increment.Band
import L14Increment.Shots
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

variable (J : Band a k α) {t : ℝ≥0} {ω : Ω}

def rawPast (t : ℝ≥0) : Set Point := sector k t ∩ Limit.markSet J.layer

theorem rawPast_meas (t : ℝ≥0) : MeasurableSet (rawPast J t) :=
  (sector_meas k t).inter (Limit.markSet_meas J.layer)

theorem rawPast_sub (ht : t ≤ T) :
    rawPast J t ⊆ (activeWindow a J.pos J.hi k T).carrier := by
  intro z hz
  exact ⟨hz.1.2.1.le.trans ht,abs_le.mp hz.1.2.2,J.support ▸ hz.2.2.2⟩

theorem marked_stays (p : ℝ≥0 → Ω → ℝ → ℝ) (T : ℝ≥0) (ω : Ω) (z : Point) :
    transform a J.lo J.hi k T p ω z ∈ Limit.markSet J.layer ↔ z ∈ Limit.markSet J.layer := by
  simp only [transform,Limit.markSet,mem_prod,mem_univ,true_and,cell]
  split
  · exact J.stays _ _
  rfl

theorem history_map {E : MarkedPRM a P F} (hb : Boxes k (observed E J.layer ω))
    {N : Measure Point} {f : Point → Point} (mf : Measurable f) (he : E.N ω = N.map f)
    (keep : ∀ z, f z ∈ Limit.markSet J.layer ↔ z ∈ Limit.markSet J.layer)
    (loc : ∀ z, (f z).1 = z.1 ∧ (f z).2.1 = z.2.1) (t : ℝ≥0) :
    (history k (observed E J.layer ω) t).toMeasure =
      (N.restrict (rawPast J t)).map (Limit.relabel J.layer ∘ f) := by
  change (clean k (observed E J.layer ω)).restrict (sector k t) = _
  rw [clean_eq hb,observed,he,Limit.select]
  ext C hc
  have mt := Limit.relabel_meas J.layer (hc.inter (sector_meas k t))
  have ms := (Limit.relabel_meas J.layer).comp mf
  rw [Measure.restrict_apply hc,Measure.map_apply (Limit.relabel_meas J.layer)
    (hc.inter (sector_meas k t)),Measure.restrict_apply mt,
    Measure.map_apply mf (mt.inter (Limit.markSet_meas J.layer)),Measure.map_apply ms hc,
    Measure.restrict_apply (ms hc)]
  congr 1
  ext z
  have e : Limit.relabel J.layer (f z) ∈ sector k t ↔ z ∈ sector k t := by
    change 0 < (f z).1 ∧ (f z).1 < t ∧ |(f z).2.1| ≤ ↑k ↔ 0 < z.1 ∧ z.1 < t ∧ |z.2.1| ≤ ↑k
    rw [(loc z).1,(loc z).2]
  simp only [mem_preimage,mem_inter_iff,rawPast,Function.comp_apply,e,keep,and_assoc]

def amp (α γ : ℝ) (k : ℕ) (y : ℝ) (x : ℝ≥0) :=
  (SHEClosed.Conditional.coefficient (.power (α:=α)) γ k y x).toReal

theorem amp_mono (α : ℝ) (hg : 0 ≤ γ) (y : ℝ) {x u : ℝ≥0} (le : u ≤ x) :
    amp α γ k y u ≤ amp α γ k y x := by
  unfold amp SHEClosed.Conditional.coefficient
  dsimp only
  by_cases hy : |y| ≤ k
  · rw [ite_eq_left hy,ite_eq_left hy]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_sub (Real.rpow_le_rpow (by positivity) (add_le_add
      (min_le_min_right _ (NNReal.coe_le_coe.mpr le)) le_rfl) hg) le_rfl
  rw [ite_eq_right hy,ite_eq_right hy]

def ratio (α γ : ℝ) (k : ℕ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) (x : ℝ≥0) :=
  share α (amp α γ k y x) (amp α γ k y (u t ω y))

theorem ratio_pred (α γ : ℝ) (k : ℕ) {u x : Paths.Field Ω}
    (hu : Paths.PredictableField F.predictable u) (hx : Paths.PredictableField F.predictable x) :
    PredictableField F (fun t ω y => ratio α γ k u t ω y (x t ω y)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have m (v : Paths.Field Ω) (hv : Paths.PredictableField F.predictable v) :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ => amp α γ k z.2 (v z.1.1 z.1.2 z.2)) :=
    Limit.clip_meas _ _ _ measurable_snd hv
  exact ((m _ hu).div (m _ hx)).pow_const α

theorem shot_strength (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ)
    (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
    (hb : Boxes k (observed D J.layer ω))
    (sp : Sparse (history k (observed D J.layer ω) t))
    {z : Point} (hz : z ∈ sector k t) :
    let b := SHEClosed.Conditional.Scheme.power (α:=α)
    let r := recipe J.layer b hk hg
    strength r (Driven.field r μ (1/k) (history k (observed D J.layer ω) t)) z =
      amp α γ k z.2.1 (stage D J.layer μ b hk hg z.1 ω z.2.1) * max z.2.2 0 := by
  intro b r
  have e := generated_at D J.layer r μ (d:=1/k) (by positivity) hb sp hz.1 hz.2.1.le z.2.1
  rw [strength,← e]
  exact congrArg (· * max z.2.2 0)
    (recipe_coeff J.layer b hk hg z.2.1 (generated D J.layer r μ (1/k) z.1 ω z.2.1))

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.marked_stays
#print axioms SHEUnified.L14Increment.history_map
#print axioms SHEUnified.L14Increment.ratio_pred
#print axioms SHEUnified.L14Increment.shot_strength
