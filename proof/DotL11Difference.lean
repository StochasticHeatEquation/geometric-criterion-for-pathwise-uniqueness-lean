import DotL11Vitali
import DotL11Cells
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {Y : Ω → ℝ} {Z A B : ℕ → Ω → ℝ}

theorem read_add {V W : Ω → ℝ} (h : Increment F P s t V) (k : Increment F P s t W) :
    Increment F P s t (fun ω => V ω + W ω) := by
  refine ⟨h.1.add k.1,h.2.1.add k.2.1,?_⟩
  intro E hE
  rw [integral_add h.2.1.integrableOn k.2.1.integrableOn,h.2.2 E hE,k.2.2 E hE,add_zero]

/-- Splitting the residual does not require individual moment bounds. -/
theorem split_probability
    (ha : TendstoInMeasure P A atTop 0) (hb : TendstoInMeasure P B atTop 0)
    (he : ∀ j ω, Y ω - Z j ω = A j ω + B j ω) :
    TendstoInMeasure P Z atTop Y := by
  rw [tendstoInMeasure_iff_norm] at ha hb ⊢
  intro ε hε
  have hh := (ha (ε/2) (half_pos hε)).add (hb (ε/2) (half_pos hε))
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) (fun j => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq,mem_union,Pi.zero_apply,sub_zero] at hω ⊢
  rw [norm_sub_rev,he] at hω
  by_contra! h
  linarith [norm_add_le (A j ω) (B j ω)]

theorem closed_parts (h : ∀ j, Increment F P s t (Z j)) (hui : UniformIntegrable Z 1 P)
    (ha : TendstoInMeasure P A atTop 0) (hb : TendstoInMeasure P B atTop 0)
    (he : ∀ j ω, Y ω - Z j ω = A j ω + B j ω) :
    ClosedIncrement F P s t Y :=
  closed_probability h hui (split_probability ha hb he)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
