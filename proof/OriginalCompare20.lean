import CellTransport20
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open Unified.Theory11
open scoped NNReal ENNReal Topology Classical
namespace SHEUnified.G20Desc
variable {D : Finset ℤ} {α : Unified.Stable.Index} {L : Model D}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Z : Ω → Cells D}

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
  {R : Measure Ξ} [IsProbabilityMeasure R] {H : Filtration ℝ≥0 mΞ}
  {M : MarkedPRM α R H} {π : Ξ → Ω} {N : MarkedPRM α P F}
  {τ : Ω → WithTop ℝ≥0} {a b : Ω → State D} {X Y : Ω → VectorPath D}
  {f : Read D}

/-- The full canonical integral against the original random measure, on
the original filtration. The candidate path and the integral are kept
literally unchanged through the equivalence. -/
theorem Realizes.original_integral_iff (r : Realizes P F Z (zone L) M π)
    (base : Calculus L M) (same : ∀ᵐ ξ ∂R, M.N ξ = N.N (π ξ))
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i))
    (ax : Adapted F (fun t ω => X ω t)) (cx : ∀ᵐ ω ∂P, IsCadlag (X ω))
    (i : ↥D) (J : Ω → Trace) :
    Unified.Stable.IsIntegral N (fun ω q => rawSite L i X (ω,q)) (fun t ω => J ω t) ↔
      UCP P (cellClip α L i Z X) J := by
  obtain ⟨V,av,cv,ev⟩ := r.regularize ax cx
  obtain ⟨_,hv,_,_⟩ := base.whole V av cv i
  let I := fun t ξ => J (π ξ) t
  have eq : Unified.Stable.IsIntegral M (fun ξ q => rawSite L i V (ξ,q)) I ↔
      Unified.Stable.IsIntegral N (fun ω q => rawSite L i X (ω,q)) (fun t ω => J ω t) := by
    refine pull_iff (x := J) (y := fun ξ => J (π ξ))
      (g := fun n ξ => primitive α (M.N ξ) (fun q => rawSite L i V (ξ,q)) n)
      (f := fun n ω => primitive α (N.N ω) (fun q => rawSite L i X (ω,q)) n)
      r.outer ?_ (ae_of_all _ fun _ _ => rfl)
    intro n
    filter_upwards [same,ev] with ξ h e t
    simp only [rawSite,h,e]
  have hm : ∀ᵐ ξ ∂R, Measurable (scalar L i (X (π ξ))) :=
    (r.lift cx).mono fun _ h => scalar_meas L i h
  have hg : ∀ᵐ ξ ∂R, ∀ q, rawSite L i V (ξ,q) =
      place (zone L i) (scalar L i (X (π ξ))) q := by
    filter_upwards [ev] with ξ e q
    simp only [rawSite,e]
  exact eq.symm.trans (full_primitive_iff (N := M) (x := fun ω => Z ω i)
    (h := fun ω => scalar L i (X ω)) (g := rawSite L i V) (I := I) (J := J)
    (zone_meas L i) (zone_fin L i) r.outer (r.projected i (zone_meas L i)
      (cz.mono fun _ c => c i)) hm hg hv.predictable hv.localCost (ae_of_all _ fun _ _ => rfl))

/-- No path change at exceptional times or in the competing solution.
The equation is required only on and after the original cut. -/
structure OriginalMarked (L : Model D) (N : MarkedPRM α P F) (τ : Ω → WithTop ℝ≥0)
    (a : Ω → State D) (X : Ω → VectorPath D) : Prop where
  adapted : Adapted F (fun t ω => X ω t)
  paths : ∀ᵐ ω ∂P, IsCadlag (X ω)
  start : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = ↑s → X ω s = a ω
  equation : ∀ i : ↥D, ∃ J : Ω → Trace,
    Unified.Stable.IsIntegral N (fun ω q => rawSite L i X (ω,q)) (fun t ω => J ω t) ∧
    (∀ᵐ ω ∂P, IsCadlag (J ω)) ∧ ∀ᵐ ω ∂P, SiteEq L i (τ ω) (X ω) (J ω)

theorem Realizes.original_marked_iff (r : Realizes P F Z (zone L) M π)
    (base : Calculus L M) (same : ∀ᵐ ξ ∂R, M.N ξ = N.N (π ξ))
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i)) :
    OriginalMarked L N τ a X ↔ CellBeyond α L P F Z τ a X := by
  constructor
  · intro h
    refine ⟨h.adapted,h.paths,h.start,fun i => ?_⟩
    obtain ⟨J,hj,cj,eq⟩ := h.equation i
    exact ⟨J,(r.original_integral_iff base same cz h.adapted h.paths i J).mp hj,cj,eq⟩
  · intro h
    refine ⟨h.adapted,h.paths,h.start,fun i => ?_⟩
    obtain ⟨J,hj,cj,eq⟩ := h.equation i
    exact ⟨J,(r.original_integral_iff base same cz h.adapted h.paths i J).mpr hj,cj,eq⟩

theorem MarkedState.original [F.IsComplete P] (h : MarkedState L N τ a X) :
    OriginalMarked L N τ a X := by
  refine ⟨h.adapted,ae_of_all _ h.paths,h.start,fun i => ?_⟩
  obtain ⟨I,hi,_,ci,ei⟩ := h.equation i
  exact ⟨fun ω t => I t ω,hi.isIntegral,ae_of_all _ ci,ei⟩

/-- For each pair of arbitrary original solution versions, all times in the
conclusions hold on a single probability-one event. -/
structure OriginalMarkedFlow (L : Model D) (N : MarkedPRM α P F) (Z : Ω → Cells D)
    (τ : Ω → WithTop ℝ≥0) (a : Ω → State D) (f : Read D) : Prop where
  measurable : Measurable f
  causal : Causal f
  solves : OriginalMarked L N τ a (originalPath L f Z τ a)
  read : ∀ X, OriginalMarked L N τ a X →
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = ↑s → ∀ u,
      X ω (s+u) = f (a ω,futureCells (Z ω) s) u
  unique : ∀ X Y, OriginalMarked L N τ a X → OriginalMarked L N τ a Y →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ ↑t → X ω t = Y ω t
  compare : ∀ b X Y, OriginalMarked L N τ a X → OriginalMarked L N τ b Y →
    ∀ᵐ ω ∂P, a ω ≤ b ω → ∀ t : ℝ≥0, τ ω ≤ ↑t →
      X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t)

theorem OriginalStrong.with_marks (h : OriginalStrong α L P F Z τ a f)
    (r : Realizes P F Z (zone L) M π) (base : Calculus L M)
    (same : ∀ᵐ ξ ∂R, M.N ξ = N.N (π ξ))
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i)) :
    OriginalMarkedFlow L N Z τ a f := by
  have conv (b : Ω → State D) (V : Ω → VectorPath D) :
      OriginalMarked L N τ b V ↔ CellBeyond α L P F Z τ b V :=
    r.original_marked_iff base same cz
  refine ⟨h.measurable,h.causal,(conv _ _).mpr h.solves,?_,?_,?_⟩
  · intro X hx
    filter_upwards [h.unique X ((conv _ _).mp hx),h.readout] with ω he hr s hs u
    have hu : τ ω ≤ ↑(s + u) :=
      hs.le.trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right bot_le))
    exact (he _ hu).symm.trans (hr s hs u)
  · intro X Y hx hy
    filter_upwards [h.unique X ((conv _ _).mp hx),h.unique Y ((conv _ _).mp hy)]
      with ω he he' t ht
    exact (he t ht).symm.trans (he' t ht)
  · intro b X Y hx hy
    filter_upwards [h.unique X ((conv _ _).mp hx),h.ordered b Y ((conv _ _).mp hy)]
      with ω he ho hab t ht
    rw [← he t ht]
    exact ho hab t ht

#check Realizes.original_integral_iff
#print axioms Realizes.original_integral_iff
#check Realizes.original_marked_iff
#print axioms Realizes.original_marked_iff
#check MarkedState.original
#print axioms MarkedState.original
#check OriginalStrong.with_marks
#print axioms OriginalStrong.with_marks

end SHEUnified.G20Desc
end

