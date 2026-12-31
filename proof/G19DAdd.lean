import G19DRecovery
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.PathSpace
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

variable {Z : Paths.Process Ω} {v : Paths.Field Ω} {δ : FiniteMeasure ℝ} {α : ℝ}

/-- No MeasurableAdd₂ instance is needed on FiniteMeasure. -/
theorem sum_finite_meas {S : Type*} [MeasurableSpace S]
    {X Y : S → FiniteMeasure ℝ} (mx : Measurable X) (my : Measurable Y) :
    Measurable (fun w => X w + Y w) := by
  have a : Measurable (fun w => (X w : Measure ℝ)) := mx.subtypeVal
  have b : Measurable (fun w => (Y w : Measure ℝ)) := my.subtypeVal
  have h : Measurable (fun w => ((X w + Y w : FiniteMeasure ℝ) : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    exact ((Measure.measurable_coe hA).comp a).add ((Measure.measurable_coe hA).comp b)
  exact h.subtype_mk

theorem sum_paths (hu : Paths.WeakData P F α μ U u) (hz : Paths.WeakData P F α δ Z v) :
    Paths.WeakData P F α (μ+δ) (U+Z) (u+v) := by
  refine ⟨fun t => @sum_finite_meas Ω (F t) (U t) (Z t) (hu.adapted t) (hz.adapted t),?_,?_,?_,?_,?_⟩
  · filter_upwards [hu.initial,hz.initial] with w hw he
    exact congrArg₂ (·+·) hw he
  · filter_upwards [hu.cadlag,hz.cadlag] with w hw he
    exact hw.add he
  · intro h
    filter_upwards [hu.gaussian h,hz.gaussian h] with w hw he
    exact hw.add he
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu.predictable
    have b : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hz.predictable
    exact a.add b
  filter_upwards [hu.leftDensity,hz.leftDensity,Measure.quasiMeasurePreserving_fst.ae hu.cadlag,
    Measure.quasiMeasurePreserving_fst.ae hz.cadlag,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with p h1 h2 hx hy ht
  have hp : 0 < p.2.toNNReal := Real.toNNReal_pos.mpr ht
  have : (𝓝[<] p.2.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  have e : Function.leftLim (fun t => (U+Z) t p.1) p.2.toNNReal =
      Function.leftLim (fun t => U t p.1) p.2.toNNReal +
      Function.leftLim (fun t => Z t p.1) p.2.toNNReal :=
    tendsto_nhds_unique ((hx.add hy).tendsto_nhdsLT_leftLim _)
      ((hx.tendsto_nhdsLT_leftLim _).add (hy.tendsto_nhdsLT_leftLim _))
  rw [e,FiniteMeasure.toMeasure_add,h1,h2]
  have hm : Measurable (u p.2.toNNReal p.1) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu.predictable
    exact a.comp ((measurable_const (a:=(p.2.toNNReal,p.1))).prodMk measurable_id)
  simp only [Paths.densityMeasure,Pi.add_apply,ENNReal.coe_add]
  exact (withDensity_add_left hm.coe_nnreal_ennreal (fun y => (v p.2.toNNReal p.1 y : ℝ≥0∞))).symm

open Unified.Gaussian

def Tested (P : Measure Ω) (μ : FiniteMeasure ℝ) (U : Paths.Process Ω) (f : ℝ → ℝ)
    (I : ℝ≥0 → Ω → ℝ) : Prop :=
  Integrable f μ.toMeasure ∧ ∀ᵐ w ∂P, ∀ t : ℝ≥0,
    Integrable f (U t w).toMeasure ∧ Integrable (deriv (deriv f)) (U t w).toMeasure ∧
    IntegrableOn (drift U f w) (Ioc 0 (t:ℝ)) volume ∧
    pair (U t w) f = pair μ f + 1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), drift U f w s) + I t w

theorem sum_tested {f : ℝ → ℝ} {I K L : ℝ≥0 → Ω → ℝ}
    (l : Tested P μ U f I) (r : Tested P δ Z f K)
    (e : ∀ᵐ w ∂P, ∀ t, L t w = I t w + K t w) :
    Tested P (μ+δ) (U+Z) f L := by
  refine ⟨l.1.add_measure r.1,?_⟩
  filter_upwards [l.2,r.2,e] with w hl hr he t
  have hd : drift (U+Z) f w = drift U f w + drift Z f w := by
    funext s
    exact integral_add_measure (hl s.toNNReal).2.1 (hr s.toNNReal).2.1
  obtain ⟨i,j,k,a⟩ := hl t
  obtain ⟨i',j',k',a'⟩ := hr t
  rw [hd]
  refine ⟨i.add_measure i',j.add_measure j',k.add k',?_⟩
  simp only [Pi.add_apply,pair,FiniteMeasure.toMeasure_add] at a a' ⊢
  rw [integral_add_measure i i',integral_add_measure l.1 r.1,integral_add k k',he t,a,a']
  ring

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.sum_paths
#print axioms SHEUnified.Group19.Triangle.sum_paths
#check @SHEUnified.Group19.Triangle.Tested
#print axioms SHEUnified.Group19.Triangle.Tested
#check @SHEUnified.Group19.Triangle.sum_tested
#print axioms SHEUnified.Group19.Triangle.sum_tested
