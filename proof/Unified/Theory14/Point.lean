import Unified.Theory14.Realize

open Classical MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {d : ℕ} {M Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m}
    {start : State d} {v : ℝ} {flow : ℝ → ℝ → State d →o State d}

def Scheme.restrict (S : Scheme d M) (A : Set M) : Scheme d A where
  accept x := S.accept x.val
  up x := S.up x.val
  update x := S.update x.val
  raises x := S.raises x.val
  common x := S.common x.val

/-- Discarding a fixed null set leaves every accepted mark and every
observable state unchanged on paths avoiding this set. -/
def Path.restrict {S : Scheme d M} {time : M → ℝ} {B A : Set M}
    (p : Path S start v time flow B) (sub : B ⊆ A) :
    Path (S.restrict A) start v (fun x => time x.val) flow (Subtype.val ⁻¹' B) where
  state := p.state
  init := p.init
  accepted := p.accepted.subtype (· ∈ A)
  valid _ hx := p.valid _ (Finset.mem_subtype.mp hx)
  advance s x hs hst htv gap := by
    have h := p.advance s x.val hs hst htv (by
      intro b hb hsb hbx
      exact congrArg Subtype.val
        (gap ⟨b,sub (p.valid b hb).1⟩ (Finset.mem_subtype.mpr hb) hsb hbx))
    by_cases hx : x.val ∈ B
    · rw [ite_eq_left (show x ∈ Subtype.val ⁻¹' B from hx)]
      rw [ite_eq_left hx] at h
      exact h
    · rw [ite_eq_right (show x ∉ Subtype.val ⁻¹' B from hx)]
      rw [ite_eq_right hx] at h
      exact h
  finish s hs hsv gap := by
    apply p.finish s hs hsv
    intro b hb
    exact gap ⟨b,sub (p.valid b hb).1⟩ (Finset.mem_subtype.mpr hb)

/-- The driver supplies its own grid, embedding, conull domain, code,
support, time simplicity, and measurable terminal representative. -/
theorem point_path_covariance [StandardBorelSpace Ω] (D : MarkedPRM a P F)
    (S : Scheme d Point) (start : State d) (hv : 0 < v)
    (flow : ℝ → ℝ → State d →o State d)
    {Y : Ω → State d} (hy : Measurable Y)
    (paths : ∀ᵐ ω ∂P, ∃ p : Path S start v (fun x => (x.1 : ℝ)) flow
      {x | D.N ω {x} ≠ 0}, Y ω = p.state v)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P := by
  obtain ⟨A,ma,ha,⟨E⟩⟩ := Exhaust.exists_grid (intensity a)
  refine marked_path_covariance D (MeasurableEmbedding.subtypeVal ma) E
    (S.restrict A) start hv flow hy ?_ hl x y
  filter_upwards [paths,D.N_null_of_intensity_null ma.compl (ae_iff.mp ha)] with ω h hn
  obtain ⟨p,hp⟩ := h
  have sub : {x | D.N ω {x} ≠ 0} ⊆ A := by
    intro x hx
    by_contra bad
    exact hx (measure_mono_null (singleton_subset_iff.mpr bad) hn)
  exact ⟨p.restrict sub,hp⟩

#print axioms Scheme.restrict
#print axioms Path.restrict
#print axioms point_path_covariance
end Unified.Theory14
