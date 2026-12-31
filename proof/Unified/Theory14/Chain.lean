import Unified.Theory14.Split

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
namespace Unified.Theory14.Levels

variable {Z : Type*} [mz : MeasurableSpace Z] {Ω X : Type}
  [m : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure X} [IsProbabilityMeasure ρ] {L : Levels Z} {N : Ω → Z}
  {r : ℕ} {i : Fin (L.dim r)} {rate : ∀ t, Fin (L.dim t) → ℝ≥0}

/-- Transfer a measurable full-probability set (in particular nonexplosion)
to the enlarged input, without assuming that the enlarged law is Poisson. -/
theorem transfer (hN : Measurable N)
    (hi : ∀ t, iIndepFun (L.counts N t) P)
    (law : ∀ t j, P.map (L.counts N t j) = poissonMeasure (rate t j))
    (D : Split P ρ L N rate r i) (hr : 0 < rate r i)
    {G : Set Z} (mg : MeasurableSet G) (hg : ∀ᵐ ω ∂P, N ω ∈ G) :
    ∀ᵐ p ∂P.prod ρ, D.new p ∈ G := by
  have zero : P (N ⁻¹' Gᶜ) = 0 := ae_iff.mp hg
  have part (k : Fin (L.dim r) → ℕ) :
      ∀ᵐ p ∂P.prod ρ, L.obs r (N p.1) = k → D.new p ∈ G := by
    have e := cylinder_density _ _ (L.cyl r) (L.cyl_gen r) (L.cyl_pi r) (Or.inl rfl)
      _ hr (split_evidence hN hi law D k)
    have h := congrArg (fun μ : Measure Z => μ Gᶜ) e
    rw [smul_apply, smul_eq_mul, Measure.map_apply D.measurable mg.compl,
      Measure.map_apply hN mg.compl, Measure.restrict_apply (D.measurable mg.compl),
      Measure.restrict_apply (hN mg.compl), measure_mono_null inter_subset_left zero,
      mul_zero] at h
    apply ae_iff.mpr
    refine measure_mono_null ?_ h
    intro p hp
    change ¬(L.obs r (N p.1) = k → D.new p ∈ G) at hp
    exact ⟨fun hmem => hp fun _ => hmem, by
      by_contra he
      exact hp fun eq => False.elim (he eq)⟩
  filter_upwards [ae_all_iff.mpr part] with p hp using hp _ rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
theorem enlarged (D : Split P ρ L N rate r i) :
    ∀ᵐ p ∂P.prod ρ, ∀ t, r ≤ t →
      ∃ j, L.obs t (D.new p) = L.obs t (N p.1) + Pi.single j 1 := by
  apply ae_all_iff.mpr
  intro t
  by_cases h : r ≤ t
  · obtain ⟨s,A,_,_,_,_,ha⟩ := D.pieces t h
    filter_upwards [ha] with p hp
    obtain ⟨j,hj,hx⟩ := hp.1
    exact fun _ => ⟨j,hp.2 _ hj hx⟩
  · exact ae_of_all _ fun _ he => False.elim (h he)

/-- Fixed-time Laplace association from a generating sequence of partitions,
independent Poisson counts and the structural insertion rule. A joint schedule
is required only for deterministic good configurations differing by one point. -/
theorem correlation {M : Type*} {d : ℕ} (S : Scheme d M) (start : State d)
    (hN : Measurable N) (terminal : Z → State d) (ht : Measurable terminal)
    (hi : ∀ t, iIndepFun (L.counts N t) P)
    (law : ∀ t j, P.map (L.counts N t j) = poissonMeasure (rate t j))
    (hp : ∀ t j, 0 < rate t j)
    (point : ∀ t, Fin (L.dim t) → Measure X) [∀ t j, IsProbabilityMeasure (point t j)]
    (D : ∀ t j, Split P (point t j) L N rate t j)
    {G : Set Z} (mg : MeasurableSet G) (hg : ∀ᵐ ω ∂P, N ω ∈ G)
    (joint : ∀ z ∈ G, ∀ w ∈ G,
      (∃ r, ∀ t, r ≤ t → ∃ j, L.obs t w = L.obs t z + Pi.single j 1) →
      ∃ (es : List (Scheme.Event d M)) (tail : State d →o State d),
        terminal z = tail (S.run false start es) ∧ terminal w = tail (S.run true start es))
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    (∫ ω, test l x (terminal (N ω)) ∂P) * (∫ ω, test l y (terminal (N ω)) ∂P) ≤
      ∫ ω, test l x (terminal (N ω)) * test l y (terminal (N ω)) ∂P := by
  refine poisson_chain_of_insertion S start hl x y (ht.comp hN) (L.fields hN) L.dim
    (L.counts N) (fun t j => (measurable_pi_apply j).comp ((L.obs_meas t).comp hN))
    hi (fun _ => rfl) (ht.comp (L.input_meas hN)) rate hp law ?_
  intro t j
  refine from_cylinders P (point t j) (L.obs t ∘ N) ((L.obs_meas t).comp hN)
    N (D t j).new hN (D t j).measurable terminal ht S start j _ (hp t j)
    (L.cyl t) (L.cyl_gen t) (L.cyl_pi t) (Or.inl rfl)
    (split_evidence hN hi law (D t j)) ?_
  have ho : ∀ᵐ p ∂P.prod (point t j), N p.1 ∈ G :=
    measurePreserving_fst.quasiMeasurePreserving.ae hg
  filter_upwards [ho, transfer hN hi law (D t j) (hp t j) mg hg, enlarged (D t j)]
    with p h₁ h₂ h₃ using joint _ h₁ _ h₂ ⟨t,h₃⟩

#print axioms transfer
#print axioms correlation
end Unified.Theory14.Levels
