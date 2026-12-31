import CellCausal20
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open scoped NNReal ENNReal Topology Classical
open Unified.Theory11
namespace SHEUnified.G20Desc
variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {α : Unified.Stable.Index} {R : Measure Ξ} [IsProbabilityMeasure R] {H : Filtration ℝ≥0 mΞ}
  {D : Finset ℤ} {Z : Ω → Cells D} {M : MarkedPRM α R H} {π : Ξ → Ω}
  {C : ↥D → Set ℝ}

variable {τ : Ω → WithTop ℝ≥0} {a : Ω → State D}
  {L : Model D} {X : Ω → VectorPath D} {Y : Ξ → VectorPath D}


/-- Exactly the marked problem, written with rawSite. The final project
adapter supplies it with Unified.Theory11.Beyond. -/
structure MarkedState (L : Model D) (M : MarkedPRM α R H) (σ : Ξ → WithTop ℝ≥0)
    (b : Ξ → State D) (Y : Ξ → VectorPath D) : Prop where
  adapted : Adapted H (fun t ξ => Y ξ t)
  paths : ∀ ξ, IsCadlag (Y ξ)
  start : ∀ᵐ ξ ∂R, ∀ s : ℝ≥0, σ ξ = ↑s → Y ξ s = b ξ
  equation : ∀ i : ↥D, ∃ I, Compensated M (rawSite L i Y) I ∧ Adapted H I ∧
    (∀ ξ, IsCadlag (fun t => I t ξ)) ∧
    ∀ᵐ ξ ∂R, SiteEq L i (σ ξ) (Y ξ) (fun t => I t ξ)

/-- The only analytic calls made by the descent argument, for general
adapted paths, prior to imposing either stochastic equation. -/
structure Calculus (L : Model D) (M : MarkedPRM α R H) : Prop where
  whole : ∀ V : Ξ → VectorPath D, Adapted H (fun t ξ => V ξ t) →
    (∀ ξ, IsCadlag (V ξ)) → ∀ i, ∃ I, Compensated M (rawSite L i V) I ∧ Adapted H I ∧
      ∀ ξ, IsCadlag (fun t => I t ξ)
  locality : ∀ (f g : Ξ × Point → ℝ) (I J : ℝ≥0 → Ξ → ℝ),
    Compensated M f I → Compensated M g J → ∀ᵐ ξ ∂R, ∀ s t : ℝ≥0, s ≤ t →
      (∀ p : Point, p.1 ∈ Ioc s t → f (ξ,p) = g (ξ,p)) → I t ξ - I s ξ = J t ξ - J s ξ
  drift : ∀ x : VectorPath D, IsCadlag x → ∀ i (s t : ℝ≥0), s < t →
    Tendsto (fun v => ∫ u in Ioc s v, heat L (x u) i ∂clock) (𝓝[<] t)
      (𝓝 (∫ u in Ioc s t, heat L (x u) i ∂clock))
  zeroBefore : ∀ (x : VectorPath D) (s : ℝ≥0), IsCadlag x →
    IsCadlag (fun v => if s ≤ v then x v else 0)

theorem Realizes.regularize (r : Realizes P F Z C M π)
    (ha : Adapted F (fun t ω => X ω t)) (hc : ∀ᵐ ω ∂P, IsCadlag (X ω)) :
    ∃ V : Ξ → VectorPath D, Adapted H (fun t ξ => V ξ t) ∧
      (∀ ξ, IsCadlag (V ξ)) ∧ (∀ᵐ ξ ∂R, V ξ = X (π ξ)) := by
  have : H.IsComplete R := r.complete
  let good := {ξ | IsCadlag (X (π ξ))}
  let V : Ξ → VectorPath D := fun ξ => if ξ ∈ good then X (π ξ) else fun _ => 0
  have hnull : R goodᶜ = 0 := ae_iff.mp (r.lift hc)
  refine ⟨V,?_,?_,?_⟩
  · intro t
    have hg : MeasurableSet[H t] good := by
      simpa only [compl_compl] using
        (Filtration.IsComplete.measurableSet_of_null (𝓕 := H) hnull t).compl
    have hm := (ha t).comp (r.past t)
    let : MeasurableSpace Ξ := H t
    have he : (fun ξ => V ξ t) = good.indicator (fun ξ => X (π ξ) t) := by
      funext ξ
      by_cases h : ξ ∈ good <;> simp [V,h]
    change Measurable (fun ξ => V ξ t)
    rw [he]
    exact hm.indicator hg
  · intro ξ
    by_cases h : ξ ∈ good
    · rw [show V ξ = X (π ξ) from ite_eq_left h]
      exact h
    rw [show V ξ = fun _ => 0 from ite_eq_right h]
    exact IsCadlag.const
  filter_upwards [r.lift hc] with ξ h
  exact ite_eq_left (show ξ ∈ good from h)

theorem Realizes.ascend (r : Realizes P F Z (zone L) M π) (base : Calculus L M)
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i))
    (hx : CellBeyond α L P F Z τ a X) :
    ∃ V, MarkedState L M (τ ∘ π) (a ∘ π) V ∧ (∀ᵐ ξ ∂R, V ξ = X (π ξ)) := by
  obtain ⟨V,hv,cv,he⟩ := r.regularize hx.adapted hx.paths
  refine ⟨V,⟨hv,cv,?_,?_⟩,he⟩
  · filter_upwards [he,r.lift hx.start] with ξ eq h s hs
    rw [eq]
    exact h s hs
  intro i
  obtain ⟨I,hi,ai,ci⟩ := base.whole V hv cv i
  exact ⟨I,hi,ai,ci,(r.equation_iff i (cz.mono fun _ h => h i) hx.paths he hi
    (ae_of_all _ ci)).mpr (hx.equation i)⟩

theorem Realizes.descend (r : Realizes P F Z (zone L) M π) (base : Calculus L M)
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i))
    (ax : Adapted F (fun t ω => X ω t)) (cx : ∀ᵐ ω ∂P, IsCadlag (X ω))
    (hy : MarkedState L M (τ ∘ π) (a ∘ π) Y)
    (he : ∀ᵐ ξ ∂R, ∀ t : ℝ≥0, τ (π ξ) ≤ ↑t → Y ξ t = X (π ξ) t) :
    CellBeyond α L P F Z τ a X := by
  obtain ⟨V,hv,cv,ev⟩ := r.regularize ax cx
  refine ⟨ax,cx,reflect_ae r.outer ?_,?_⟩
  · filter_upwards [he,hy.start] with ξ eq h s hs
    rw [← eq s hs.le]
    exact h s hs
  intro i
  obtain ⟨I,hi,_,_,eq⟩ := hy.equation i
  obtain ⟨J,hj,_,cj⟩ := base.whole V hv cv i
  apply (r.equation_iff i (cz.mono fun _ h => h i) cx ev hj (ae_of_all _ cj)).mp
  filter_upwards [ev,he,eq,base.locality _ _ _ _ hi hj] with ξ e h hq hl s t hs ht
  have same (u : ℝ≥0) (hu : s ≤ u) : Y ξ u = V ξ u := by
    rw [e]
    exact h _ (hs.trans (WithTop.coe_le_coe.mpr hu))
  have diff := hl s t ht (by
    intro p hp
    have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨s,hp.1⟩
    have pe : Function.leftLim (Y ξ) p.1 = Function.leftLim (V ξ) p.1 := by
      apply tendsto_nhds_unique ((hy.paths ξ).tendsto_nhdsLT_leftLim p.1)
      apply ((cv ξ).tendsto_nhdsLT_leftLim p.1).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp.1)] with u hu
      exact (same u (show s < u from hu).le).symm
    simp only [rawSite,place,scalar,erase,pe])
  have hd : (∫ u in Ioc s t, heat L (Y ξ u) i ∂clock) =
      ∫ u in Ioc s t, heat L (V ξ u) i ∂clock := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [same u hu.1.le]
  rw [← same t ht,← same s le_rfl,← hd,← diff]
  exact hq s t hs ht

/-- A strong continuation on the original space, with common causal reader
and comparisons against every solution of the original (unmarked) equation. -/
structure OriginalStrong (α : Unified.Stable.Index) (L : Model D) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0)
    (a : Ω → State D) (f : Read D) : Prop where
  measurable : Measurable f
  causal : Causal f
  solves : CellBeyond α L P F Z τ a (originalPath L f Z τ a)
  readout : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = ↑s → ∀ u,
    originalPath L f Z τ a ω (s+u) = f (a ω,futureCells (Z ω) s) u
  unique : ∀ X, CellBeyond α L P F Z τ a X →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ ↑t → originalPath L f Z τ a ω t = X ω t
  ordered : ∀ b X, CellBeyond α L P F Z τ b X →
    ∀ᵐ ω ∂P, a ω ≤ b ω → ∀ t : ℝ≥0, τ ω ≤ ↑t →
      originalPath L f Z τ a ω t ≤ X ω t ∧
        (0 ≤ a ω → 0 ≤ originalPath L f Z τ a ω t)

/-- Descend a marked solution. Only the marked problem is used as input.
In particular the original random initial data are never resampled. -/
theorem Realizes.transport (r : Realizes P F Z (zone L) M π) (base : Calculus L M)
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i)) (hz : CellAdapted F Z)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (ha : Measurable[hτ.measurableSpace] a)
    {f : Read D} (mf : Measurable f) (cf : Causal f)
    (hy : MarkedState L M (τ ∘ π) (a ∘ π) Y)
    (hr : ∀ᵐ ξ ∂R, ∀ s : ℝ≥0, τ (π ξ) = ↑s → ∀ u,
        Y ξ (s+u) = f (a (π ξ),futureCells (Z (π ξ)) s) u)
    (hu : ∀ V, MarkedState L M (τ ∘ π) (a ∘ π) V →
        ∀ᵐ ξ ∂R, ∀ t : ℝ≥0, τ (π ξ) ≤ ↑t → Y ξ t = V ξ t)
    (ho : ∀ b V, MarkedState L M (τ ∘ π) b V →
        ∀ᵐ ξ ∂R, a (π ξ) ≤ b ξ → ∀ t : ℝ≥0, τ (π ξ) ≤ ↑t →
          Y ξ t ≤ V ξ t ∧ (0 ≤ a (π ξ) → 0 ≤ Y ξ t)) :
    OriginalStrong α L P F Z τ a f := by
  let X := originalPath L f Z τ a
  have hj := r.jump_update (τ := τ) cz hy.paths (fun i => by
    obtain ⟨I,hi,_,ci,ei⟩ := hy.equation i
    exact ⟨I,hi,ci,ei⟩) (fun ξ => base.drift _ (hy.paths ξ))
  have he : ∀ᵐ ξ ∂R, IsCadlag (X (π ξ)) ∧
      ∀ t : ℝ≥0, τ (π ξ) ≤ ↑t → Y ξ t = X (π ξ) t := by
    filter_upwards [r.lift hf,r.lift cz,hj,hr,hy.start] with ξ h c j g h0
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp h
    have e : X (π ξ) = fun t => if s ≤ t then Y ξ t else 0 :=
      original_eq (a := a) cf c hs.symm (hy.paths ξ) (h0 s hs.symm) (j s hs.symm) (g s hs.symm)
    rw [e]
    exact ⟨base.zeroBefore _ _ (hy.paths ξ),fun t ht =>
      (ite_eq_left (WithTop.coe_le_coe.mp (hs.trans_le ht))).symm⟩
  have ce : ∀ᵐ ω ∂P, IsCadlag (X ω) := reflect_ae r.outer (he.mono fun _ h => h.1)
  have sol := r.descend base cz (original_adapted mf hτ hz ha) ce hy (he.mono fun _ h => h.2)
  refine ⟨mf,cf,sol,reflect_ae r.outer ?_,?_,?_⟩
  · filter_upwards [he,hr] with ξ h h' s hs u
    exact (h.2 (s+u) (hs.trans_le (WithTop.coe_le_coe.mpr le_self_add))).symm.trans (h' s hs u)
  · intro V hv
    obtain ⟨W,hw,ew⟩ := r.ascend base cz hv
    apply reflect_ae r.outer
    filter_upwards [he,hu W hw,ew] with ξ h q e t ht
    exact (h.2 t ht).symm.trans ((q t ht).trans (congrFun e t))
  · intro b V hv
    obtain ⟨W,hw,ew⟩ := r.ascend base cz hv
    apply reflect_ae r.outer
    filter_upwards [he,ho _ W hw,ew] with ξ h q e hab t ht
    have hq := q hab t ht
    rw [h.2 t ht,e] at hq
    exact hq

omit [IsProbabilityMeasure P] in
theorem OriginalStrong.nonnegative {f : Read D} (h : OriginalStrong α L P F Z τ a f) :
    ∀ᵐ ω ∂P, 0 ≤ a ω → ∀ t : ℝ≥0, τ ω ≤ ↑t → 0 ≤ originalPath L f Z τ a ω t := by
  filter_upwards [h.ordered _ _ h.solves] with ω ho ha t ht
  exact (ho le_rfl t ht).2 ha

universe u v

/-- The exact marked-space theorems used in the adapter, with all base
spaces universally quantified. Nothing concerning a solution driven by
the projected cells is an input. -/
def MarkedAPI (α : Unified.Stable.Index) (L : Model D) (f : Read D) : Prop :=
  ∀ {E : Type u} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mE} [G.IsComplete Q] [G.IsRightContinuous]
    (N : MarkedPRM α Q G), Calculus L N ∧
      ∀ (W : E → Cells D), (∀ i, Unified.Stable.IsIntegral N (fun _ => siteField (zone L i))
        (fun t p => W p i t)) → (∀ᵐ p ∂Q, ∀ i, IsCadlag (W p i)) →
      ∀ (σ : E → WithTop ℝ≥0) (b : E → State D) (hσ : IsStoppingTime G σ),
      (∀ᵐ p ∂Q, σ p ≠ ⊤) → Measurable[hσ.measurableSpace] b →
        ∃ Y, MarkedState L N σ b Y ∧
          (∀ᵐ p ∂Q, ∀ s : ℝ≥0, σ p = ↑s → ∀ u, Y p (s+u) = f (b p,futureCells (W p) s) u) ∧
          (∀ V, MarkedState L N σ b V → ∀ᵐ p ∂Q, ∀ t : ℝ≥0, σ p ≤ ↑t → Y p t = V p t) ∧
          ∀ c V, MarkedState L N σ c V → ∀ᵐ p ∂Q, b p ≤ c p → ∀ t : ℝ≥0, σ p ≤ ↑t →
            Y p t ≤ V p t ∧ (0 ≤ b p → 0 ≤ Y p t)

theorem discharge {f : Read D} (mf : Measurable f) (cf : Causal f)
    (marked : MarkedAPI.{u} α L f) (hz : CellAdapted F Z) (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i))
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (ha : Measurable[hτ.measurableSpace] a)
    {E : Type u} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mE} {N : MarkedPRM α Q G} {ρ : E → Ω}
    (r : Realizes P F Z (zone L) N ρ) : OriginalStrong α L P F Z τ a f := by
  have : G.IsComplete Q := r.complete
  have : G.IsRightContinuous := r.right
  obtain ⟨base,h⟩ := marked N
  obtain ⟨Y,hy,hr,hu,ho⟩ := h (Z ∘ ρ) r.integral (r.lift cz)
    (τ ∘ ρ) (a ∘ ρ) (r.stop hτ) (r.lift hf) (r.initial hτ ha)
  exact r.transport base cz hz hτ hf ha mf cf hy hr hu ho

/-- Only equality of the given process law to a marked reference law is
needed. The reference does not contain the given stopping time or initial
data. No joint coupling, marks or filtration extension are supplied. -/
theorem solve_from_law {A : Type u} [mA : MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {B : Type v} [mB : MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] {ν : Measure B} [IsProbabilityMeasure ν] {G : Filtration ℝ≥0 mA}
    {K : Filtration ℝ≥0 mB} {f : Read D} {U : A → Cells D} {W : B → Cells D}
    {σ : A → WithTop ℝ≥0} {b : A → State D}
    (mf : Measurable f) (cf : Causal f) (marked : MarkedAPI.{max u v} α L f)
    (hz : CellAdapted G U) (cz : ∀ᵐ ω ∂μ, ∀ i, IsCadlag (U ω i))
    (hi : independentFuture μ G U)
    (M : MarkedPRM α ν K) (hw : CellAdapted K W)
    (cw : ∀ᵐ ξ ∂ν, ∀ i, IsRightContinuous (W ξ i))
    (hwint : ∀ i, Unified.Stable.IsIntegral M (fun _ => siteField (zone L i)) (fun t ξ => W ξ i t))
    (hlaw : μ.map U = ν.map W)
    (hs : IsStoppingTime G σ) (hf : ∀ᵐ ω ∂μ, σ ω ≠ ⊤) (hb : Measurable[hs.measurableSpace] b) :
    OriginalStrong α L μ G U σ b f := by
  have r := realization hz hw hlaw hi (cz.mono fun _ h i => (h i).isRightContinuous)
    cw M (zone L) hwint
  exact discharge (mE := ambient (extend μ ν W hz.full)) mf cf marked hz cz hs hf hb r

#check Realizes.regularize
#print axioms Realizes.regularize
#check Realizes.ascend
#print axioms Realizes.ascend
#check Realizes.descend
#print axioms Realizes.descend
#check Realizes.transport
#print axioms Realizes.transport
#check OriginalStrong.nonnegative
#print axioms OriginalStrong.nonnegative
#check discharge
#print axioms discharge
#check solve_from_law
#print axioms solve_from_law
end SHEUnified.G20Desc
end
