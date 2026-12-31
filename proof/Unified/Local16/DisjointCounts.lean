import Unified.Local16.CountBracket

/-! Additivity of compensated counts for disjoint predictable tests. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (w v : Test a F) {g : Ω × Point → ℝ}

def join (h : ∀ z, w.k z = 0 ∨ v.k z = 0) : Test a F where
  k := fun z => w.k z + v.k z
  A := ⟨w.A.carrier ∪ v.A.carrier, w.A.measurable.union v.A.measurable,
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr w.A.finite,lt_top_iff_ne_top.mpr v.A.finite⟩) |>.ne⟩
  pred := Measurable.add w.pred v.pred
  binary z := by
    rcases h z with h|h
    · simpa [h] using v.binary z
    · simpa [h] using w.binary z
  supp z hz := by
    rw [w.supp z (fun hw => hz (.inl hw)),v.supp z (fun hv => hz (.inr hv)),add_zero]

variable (D : MarkedPRM a P F)

def noise (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  w.count D t ω - w.charge g t ω

theorem count_add (h : ∀ z, w.k z = 0 ∨ v.k z = 0) :
    ∀ᵐ ω ∂P, ∀ t, (w.join v h).count D t ω = w.count D t ω + v.count D t ω := by
  filter_upwards [D.version w.A,D.version v.A] with ω hw hv
  intro t
  exact integral_add
    (MarkedPRM.finite_section w.A w.pred w.bound w.supp ω
      (hw.trans_ne (ENNReal.natCast_ne_top _))).integrableOn
    (MarkedPRM.finite_section v.A v.pred v.bound v.supp ω
      (hv.trans_ne (ENNReal.natCast_ne_top _))).integrableOn

theorem charge_add (h : ∀ z, w.k z = 0 ∨ v.k z = 0) (hg : MarkedPredictable F g)
    (hb : ∀ z, |g z| ≤ 1) (t : ℝ≥0) (ω : Ω) :
    (w.join v h).charge g t ω = w.charge g t ω + v.charge g t ω := by
  have he (p) : (w.join v h).weight g (ω,p) = w.weight g (ω,p) + v.weight g (ω,p) :=
    mul_add _ _ _
  unfold charge
  simp_rw [he]
  exact integral_add (section_int (w.weight_simple hg hb) ω).integrableOn
    (section_int (v.weight_simple hg hb) ω).integrableOn

theorem noise_add (h : ∀ z, w.k z = 0 ∨ v.k z = 0) (hg : MarkedPredictable F g)
    (hb : ∀ z, |g z| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ t, (w.join v h).noise D g t ω = w.noise D g t ω + v.noise D g t ω := by
  filter_upwards [w.count_add v D h] with ω hw
  intro t
  unfold noise
  rw [hw,w.charge_add v h hg hb]
  ring

end Unified.Local16.Test
