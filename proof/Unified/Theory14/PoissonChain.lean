import Unified.Theory14.Cells

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Unified.Theory14

variable {Z : Type*} [MeasurableSpace Z] {M Ω : Type} [MeasurableSpace M]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Levels Z} {η : Measure M} {d : ℕ}

/-- Poisson-chain association on a generating nested cell representation.
The good set is assumed full only for the original process. No comparison,
conditional mean inequality or inserted-law regularity is an input. -/
theorem poisson_chain (E : Levels.Cells L η) {N : Ω → Z} (hN : Measurable N)
    (hi : ∀ t, iIndepFun (L.counts N t) P)
    (law : ∀ t j, P.map (L.counts N t j) = poissonMeasure (E.rate t j))
    (put : Ω × M → Z) (mp : Measurable put)
    (add : ∀ t j (p : Ω × M), p.2 ∈ E.cell t j →
      L.obs t (put p) = L.obs t (N p.1) + Pi.single j 1)
    (S : Scheme d M) (start : State d) {v : ℝ} (hv : 0 < v)
    (time : M → ℝ) (flow : ℝ → ℝ → State d →o State d)
    (points : Z → Set M) (V : Z → State d) (mv : Measurable V)
    {G : Set Z} (mg : MeasurableSet G) (hg : ∀ᵐ ω ∂P, N ω ∈ G)
    (loc : ∀ z ∈ G, ∀ t j, (points z ∩ E.cell t j).Finite)
    (support : ∀ z ∈ G, ∀ t j, 0 < L.obs t z j ↔ ∃ a ∈ points z, a ∈ E.cell t j)
    (simple : ∀ z ∈ G, InjOn time (points z))
    (paths : ∀ z ∈ G, ∃ p : Path S start v time flow (points z), V z = p.state v)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    (∫ ω, test l x (V (N ω)) ∂P) * (∫ ω, test l y (V (N ω)) ∂P) ≤
      ∫ ω, test l x (V (N ω)) * test l y (V (N ω)) ∂P := by
  refine Levels.correlation S start hN V mv hi law
    (fun t j => ENNReal.toNNReal_pos (E.pos t j) (E.finite t j))
    E.point (E.split P N put mp add) mg hg ?_ hl x y
  intro z hz w hw h
  obtain ⟨r,hr⟩ := h
  have sub : points z ⊆ points w := by
    apply E.include_points (loc w hw) (support z hz) (support w hw)
    filter_upwards [eventually_ge_atTop r] with t ht
    obtain ⟨j,hj⟩ := hr t ht
    rw [hj]
    exact fun _ => Nat.le_add_right _ _
  obtain ⟨p,hp⟩ := paths z hz
  obtain ⟨q,hq⟩ := paths w hw
  rw [hp,hq]
  exact merge_paths p q hv sub (simple w hw)

#print axioms poisson_chain
end Unified.Theory14
