import Unified.DotTakeover.G04PieceR14
open MeasureTheory Set Filter Unified SheTheorem Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.ArcTest

/-- Pathwise remaining evolution. The mass exit is distinct from the
minimum of mass and clock exits. No adaptedness is asserted of the
random recursion index. -/
structure Future (u : Profile) (X : ℝ≥0 → Iterate.Space) (τ : WithTop ℝ≥0)
    (α c L : ℝ) (T R r : ℝ≥0) (μ : Iterate.Space) (l : List Hit) : Prop where
  right : ∀ t, r ≤ t → ContinuousWithinAt X (Ioi t) t
  left : ∀ t, r < t → ∃ ξ, Tendsto X (𝓝[<] t) (𝓝 ξ)
  below : ∀ t, r ≤ t → (t : WithTop ℝ≥0) < τ → mass (X t) < L
  cross : ∀ t, r ≤ t → τ = ↑t → L ≤ mass (X t)
  density : ∀ t ∈ Ioc r R, (Function.leftLim X t).toMeasure = Paths.densityMeasure (u t)
  arcs : Trace (marginal ((fuel α u).restrict (slab 0 R))) (leftMass X) c R (mass (X R))
    r (mass μ) l
  mild : ∀ A, MeasurableSet A →
    (heat (X R) (T-R)).real A = (heat μ (T-r)).real A -
      c * (∫ p in slab r R, probe T A 0 p.1 p.2 ∂fuel α u) + pay (probe T A 0) id l

variable {c α L y z : ℝ} {μ ν : Iterate.Space} {W : Iterate.Family}
    {A : Set ℝ} {r s t T R : ℝ≥0} {u : Profile} {X : ℝ≥0 → Iterate.Space}
    {τ : WithTop ℝ≥0} {l : List Hit}

theorem last (hw : GlobalLaw α c W) (hu : Segment W μ u r R)
    (hr : r ≤ R) (hT : R ≤ T) (hm : mass μ < L) (hτ : τ = ⊤)
    (hx : ∀ t, r ≤ t → X t = flow W μ (t-r)) :
    Future u X τ α c L T R r μ [] := by
  have h (s : ℝ≥0) : Piece W μ X r s := fun t ht => hx t ht.1
  refine ⟨?_,?_,?_,?_,fun _ ht => piece_density hw (h R) hu ht,?_,?_⟩
  · intro t ht
    exact piece_right hw (h (t+1)) ⟨ht,lt_add_one t⟩
  · intro t ht
    exact ⟨_,piece_left hw (h t) ⟨ht,le_rfl⟩⟩
  · intro t ht _
    rw [hx t ht]
    exact (flow_le hw μ _).trans_lt hm
  · intro t _ he
    rw [hτ] at he
    exact ((WithTop.coe_lt_top t).ne' he).elim
  · refine Trace.last hr (piece_mass hw (h R) hu le_rfl) ?_
    rw [hx R hr,mass_shift hw hu hr,marg_eq _ _ le_rfl]
  intro A hA
  rw [hx R hr,heat_shift hw hu hr hT hA]
  simp [pay]

theorem freeze (u : Profile) (α c : ℝ) (T : ℝ≥0)
    (hr : r = R) (hm : L ≤ mass μ) (hτ : τ = ↑r)
    (hx : ∀ t, r ≤ t → X t = μ) :
    Future u X τ α c L T R r μ [] := by
  subst R
  subst τ
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [ContinuousWithinAt,hx t ht]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hx a (ht.trans (le_of_lt ha))).symm
  · intro t ht
    refine ⟨μ,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with a ha
    exact (hx a (le_of_lt ha)).symm
  · intro t ht he
    exact ((WithTop.coe_lt_coe.mp he).not_ge ht).elim
  · intro t ht _
    rwa [hx t ht]
  · simp
  · apply Trace.last le_rfl <;> simp [hx r le_rfl]
  intro A _
  simp [hx r le_rfl,slab,pay]

theorem loss_split (hr : r ≤ s) (hs : s ≤ R)
    (hf : fuel α u (slab 0 R) < ∞) (T : ℝ≥0) (hA : MeasurableSet A) :
    (∫ p in slab r R, probe T A 0 p.1 p.2 ∂fuel α u) =
      (∫ p in slab r s, probe T A 0 p.1 p.2 ∂fuel α u) +
      (∫ p in slab s R, probe T A 0 p.1 p.2 ∂fuel α u) := by
  let : IsFiniteMeasure ((fuel α u).restrict (slab 0 R)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi : IntegrableOn (fun p : ℝ × ℝ => probe T A 0 p.1 p.2) (slab 0 R) (fuel α u) :=
    Integrable.of_bound (probe_meas T hA).aestronglyMeasurable 1 (ae_of_all _ (fun p => pb T hA _ _))
  have hsub (x y : ℝ≥0) (hy : y ≤ R) : slab x y ⊆ slab 0 R :=
    fun _ h => ⟨⟨lt_of_le_of_lt x.coe_nonneg h.1.1,h.1.2.trans hy⟩,trivial⟩
  rw [slab_split hr hs]
  exact setIntegral_union (disjoint_left.mpr fun _ a b => b.1.1.not_ge a.1.2)
    (slab_meas _ _) (hi.mono_set (hsub _ _ hs)) (hi.mono_set (hsub _ _ le_rfl))

theorem join (hw : GlobalLaw α c W) (hu : Segment W μ u r s)
    (hr : r < s) (hs : s ≤ R) (hT : R ≤ T) (hm : mass μ < L)
    (hτ : (s:WithTop ℝ≥0) ≤ τ) (hf : fuel α u (slab 0 R) < ∞)
    (hx : Piece W μ X r s) (hz : 0 ≤ z)
    (he : Atom (flow W μ (s-r)) ν y z)
    (tail : Future u X τ α c L T R s ν l) :
    Future u X τ α c L T R r μ (⟨s,y,z⟩ :: l) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases lt_or_ge t s with h|h
    · exact piece_right hw hx ⟨ht,h⟩
    exact tail.right t h
  · intro t ht
    rcases le_or_gt t s with h|h
    · exact ⟨_,piece_left hw hx ⟨ht,h⟩⟩
    exact tail.left t h
  · intro t ht htτ
    rcases lt_or_ge t s with h|h
    · rw [hx t ⟨ht,h⟩]
      exact (flow_le hw μ _).trans_lt hm
    exact tail.below t h htτ
  · intro t _ htτ
    exact tail.cross t (WithTop.coe_le_coe.mp (hτ.trans_eq htτ)) htτ
  · intro t ht
    rcases le_or_gt t s with h|h
    · exact piece_density hw hx hu ⟨ht.1,h⟩
    exact tail.density t ⟨h,ht.2⟩
  · refine Trace.step hr hs (piece_mass hw hx hu hs) ?_
    change Trace _ _ _ _ _ (s:ℝ) (leftMass X s + z) l
    rw [leftMass,Real.toNNReal_coe,left_eq hw hx (show s ∈ Ioc r s from ⟨hr,le_rfl⟩),
       ← atom_mass he hz]
    exact tail.arcs
  intro A hA
  rw [tail.mild A hA,atom_heat he hz (hs.trans hT) hA,heat_shift hw hu hr.le (hs.trans hT) hA,
    loss_split hr.le hs hf T hA]
  simp only [pay,List.map_cons,List.sum_cons,id_eq]
  ring

theorem Future.cadlag (h : Future u X τ α c L T R 0 μ l) : IsCadlag X := by
  refine ⟨fun t => h.right t bot_le,fun t => ?_⟩
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with e|e
  · subst t
    exact ⟨μ,by simp [nhdsWithin]⟩
  exact h.left t e

end G04.Dual.ArcTest
