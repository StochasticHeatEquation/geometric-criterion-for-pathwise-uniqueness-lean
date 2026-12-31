import Unified.DotTakeover.CriticalDimensionV24
import Unified.L15Boundary.V19Original

/-!
Composition at the physical exponent. The strict spectral result, the
boundary mass, the dimension and the inclusive critical case apply to one
and the same witness. Detection is the sole undischarged input to the pair
and hence to the final equivalence.
-/
noncomputable section
open MeasureTheory Set Unified SheTheorem SHEClosed.Joint
open scoped NNReal ENNReal Topology
namespace SHEUnified.OriginalSeparation
open L40 BoundaryFive CriticalGeometry
open Unified.Local17.Physical (orderedAlpha orderedKernel)
universe r w d v
local notation "FM" => FiniteMeasure ℝ
variable {α γ ρ : ℝ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- The spectral data are chosen before the start. No equality of two
separately chosen eigenfunctions or extensions is used. -/
theorem fixed_witness_r29 (i : Option Stable.Index)
    (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{0} i hg
    let σ := V8Critical.actualRho i γ hg
    ∃ (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{0} (orderedAlpha i) γ K σ Φ G ∧
      K = (selectSpectrum ha hg).kernel ∧ σ = rhoOf ha hg ∧
      dimensionOf ha hg = 1-2*σ ∧
      BoundaryConclusions.{w} K (orderedAlpha i) γ σ Φ ∧
      MassConclusion.{w} (orderedAlpha i) γ σ Φ ∧
      (0 < 1-2*σ ∧ 1-2*σ < 1) ∧
      (1 ≤ scaling (orderedAlpha i) γ + σ → ∀ μ : FM, μ ≠ 0 →
        V8Critical.PathwiseUnique.{w} (orderedAlpha i) γ μ) ∧
      (dimensionOf ha hg ≤ (3-orderedAlpha i)/(orderedAlpha i*(1-γ)) - 1 ↔
        1 ≤ scaling (orderedAlpha i) γ + σ) ∧
      (dimensionOf ha hg = (3-orderedAlpha i)/(orderedAlpha i*(1-γ)) - 1 ↔
        scaling (orderedAlpha i) γ + σ = 1) ∧
      ((3-orderedAlpha i)/(orderedAlpha i*(1-γ)) - 1 < dimensionOf ha hg ↔
        scaling (orderedAlpha i) γ + σ < 1) := by
  intro K σ
  obtain ⟨Φ,G,q,_,_,_,_,_,_,bounds,_,_,_,crit⟩ := CriticalDimensionV24.fixed_data.{w} i hg
  obtain ⟨kernel,exponent,ed,bd,side,edge,gap⟩ := paper_conclusions_same_witness.{w,0} ha hg q
  exact ⟨Φ,G,q,kernel,exponent,ed,bd,bd.mass,bounds,crit,side,edge,gap⟩

private theorem as_index (ha : 1 < α ∧ α ≤ 2) : ∃ i, α = orderedAlpha i := by
  rcases lt_or_eq_of_le ha.2 with h | h
  · exact ⟨some ⟨α,ha.1,h⟩,rfl⟩
  · exact ⟨none,h⟩

/-- The probe is read from the supplied witness itself, including at the
lower endpoint of the admissible interval for γ. -/
theorem separation_with_witness_r29 (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {K : Local17.Physical.Law} {σ : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
    (q : Group12.PaperWitness.{0} α γ K σ Φ G) (det : DetectionV8.{w,d}) :
    ∀ ρ : ℝ, ρ ∈ Ioo (0:ℝ) (1/2) → BoundaryFive.SomeReturn.{w} α γ ρ →
      BoundaryFive.BoundaryExponent.{w} α γ ρ →
      (3-α)/(2*(α-α*γ)) + ρ < 1 →
      ∀ μ : FM, μ ≠ 0 → AtTwo.{v} α γ μ := by
  intro ρ range ret bd strict μ nz
  have e : Common.{w} α γ ρ := ⟨range,ret,bd⟩
  have detection := detection_v8 det α γ ha hg
  have spec := BoundaryFive.spectrum_of_paper q
  rcases ha.2.eq_or_lt with eq | lt
  · subst α
    have kernel := q.2.1 _ (Local17.Physical.white_actual_law.{0} hg)
    rw [← kernel] at spec
    exact white_at_two (white_via_spectrum.{w,d,v,0} hg (fun _ => ⟨σ,Φ,spec⟩)
      (white_detection_iff.mp detection) (white_common.mp e) strict μ nz)
  let j : Stable.Index := ⟨α,ha.1,lt⟩
  have kernel := q.2.1 _ (Local17.Physical.jump_actual_law.{0} (a := j) hg)
  rw [← kernel] at spec
  exact jump_at_two (a := j) (jump_via_spectrum.{w,d,v,0} (a := j) hg
    (fun _ => ⟨σ,Φ,spec⟩) (jump_detection_iff.mp detection)
    (jump_common.mp e) strict μ nz)

/-- The original detection requirement is equivalent to its restriction
to the deterministic exponent selected by R16 on the strict side. This
equivalence does not assume any supply of physical trials. -/
theorem detection_selected_r29 :
    DetectionV8.{w,d} ↔
      ∀ (α γ : ℝ) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1),
        (3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg →
        ∀ μ : FM, μ ≠ 0 → AdmissibleDetected.{d} α γ μ := by
  constructor
  · intro det α γ ha hg strict
    obtain ⟨ret,_,bd⟩ := actual_return_boundary.{w,w} ha hg
    exact det α γ ha.1 ha.2 hg.1 hg.2 (rhoOf ha hg) ret bd ((separation_iff ha hg).mp strict)
  · intro det α γ ha hu hl ht ρ ret _ rate
    have eq := (exact_return_iff ⟨ha,hu⟩ ⟨hl,ht⟩).mp ret
    subst ρ
    exact det α γ ⟨ha,hu⟩ ⟨hl,ht⟩ ((separation_iff ⟨ha,hu⟩ ⟨hl,ht⟩).mpr rate)

/-- Detection in one universe of the return hypothesis suffices in any
other. Only the deterministic exponent is transported. The detected
probability space itself and the law on it are unchanged. -/
theorem detection_transfer_r29 (det : DetectionV8.{r,d}) : DetectionV8.{w,d} :=
  detection_selected_r29.mpr (detection_selected_r29.mp det)

/-- Original separation with the two return estimates compared on the
physical law and with an independent universe for the coupled space. -/
theorem separation_r29 (det : DetectionV8.{r,d}) : SeparationV8.{w,v} := by
  intro α γ ha hu hl ht
  obtain ⟨i,rfl⟩ := as_index ⟨ha,hu⟩
  obtain ⟨_,_,q,_⟩ := fixed_witness_r29.{w} i ⟨ha,hu⟩ ⟨hl,ht⟩
  exact separation_with_witness_r29 ⟨ha,hu⟩ ⟨hl,ht⟩ q (detection_transfer_r29 det)

/-- The synchronized all-time equality is excluded by the mass event on
the single time slice at two. Equality in the threshold uses criticality. -/
private theorem at_index_split (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (common : Common.{w} α γ ρ)
    (crit : 1 ≤ scaling α γ + ρ → ∀ μ : FM, μ ≠ 0 → V8Critical.PathwiseUnique.{w} α γ μ)
    (μ : FM) (nz : μ ≠ 0) (pair : scaling α γ + ρ < 1 → AtTwo.{w} α γ μ) :
    AtIndex.{w} α γ (1-2*ρ) ha.1 μ := by
  rcases lt_or_eq_of_le ha.2 with lt|eq
  · let a : Stable.Index := ⟨α,ha.1,lt⟩
    rw [AtIndex,dite_eq_left lt]
    have e := (jump_common (a := a)).mp common
    refine ⟨(jumpStart.{w} (a := a) hg.1 hg.2 μ nz).1,?_,?_⟩
    · intro S m P ip F rc fc N X u sol t ht
      exact (e.2.2.2 μ nz N sol t ht).mono fun _ hv => allOfOne hv
    rw [jumpUnique_iff nz]
    refine iffOfSplit ha.1 ha.2 hg.1 hg.2 (fun h => (V8Critical.to_jump a (crit h μ nz)).1) ?_
    intro h
    simpa only [Stable.SameNoise,ite_true,Couple.JumpPathwiseUnique] using
      ((jump_at_two_iff (a := a) nz).mp (pair h)).not_unique
  subst α
  rw [AtIndex,dite_eq_right (lt_irrefl (2:ℝ))]
  have e := white_common.mp common
  refine ⟨(whiteStart.{w} hg.1 hg.2 μ nz).1,?_,?_⟩
  · intro S m P ip F rc fc W X u sol t ht
    exact (e.2.2.2 μ nz W sol t ht).mono fun _ hv => allOfOne hv
  rw [whiteUnique_iff nz]
  exact iffOfSplit ha.1 ha.2 hg.1 hg.2 (fun h => V8Critical.to_white (crit h μ nz))
    (fun h => ((white_at_two_iff nz).mp (pair h)).not_unique)

/-- The entire closed side, including the equality case, needs no
detection theorem. The dimension is the same one as on the open side. -/
theorem critical_at_dimension_r29 (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (side : dimensionOf ha hg ≤ (3-α)/(α*(1-γ)) - 1) :
    dimensionOf ha hg ∈ Ioo (0:ℝ) 1 ∧
    ∀ μ : FM, μ ≠ 0 → AtIndex.{w} α γ (dimensionOf ha hg) ha.1 μ := by
  obtain ⟨i,rfl⟩ := as_index ha
  obtain ⟨_,_,_,_,_,ed,bd,_,bounds,crit,closed,_⟩ := fixed_witness_r29.{w} i ha hg
  rw [ed]
  refine ⟨bounds,?_⟩
  intro μ nz
  exact at_index_split ha hg ⟨bd.exponent,bd.returns,bd.dimension⟩ crit μ nz
    (fun h => (not_lt_of_ge (closed.mp side) h).elim)

/-- With the deterministic dimension fixed, the strict alternative gives
a pair from every nonzero initial measure on one usual filtration. -/
theorem at_dimension_r29 (sep : SeparationV8.{w,w})
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    dimensionOf ha hg ∈ Ioo (0:ℝ) 1 ∧
    ∀ μ : FM, μ ≠ 0 → AtIndex.{w} α γ (dimensionOf ha hg) ha.1 μ ∧
      ((3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg → AtTwo.{w} α γ μ) := by
  obtain ⟨i,rfl⟩ := as_index ha
  obtain ⟨_,_,_,_,_,ed,bd,_,bounds,crit,_,_,gap⟩ := fixed_witness_r29.{w} i ha hg
  refine ⟨ed.symm ▸ bounds,?_⟩
  intro μ nz
  have pair := fun h => sep _ γ ha.1 ha.2 hg.1 hg.2 _ bd.exponent bd.returns bd.dimension h μ nz
  refine ⟨?_,fun h => pair (gap.mp h)⟩
  rw [ed]
  exact at_index_split ha hg ⟨bd.exponent,bd.returns,bd.dimension⟩ crit μ nz pair

def UnifiedV8 : Prop :=
  ∀ α γ : ℝ, ∀ ha : 1 < α, α ≤ 2 → 1/α ≤ γ → γ < 1 →
    ∃ D : ℝ, 0 < D ∧ D < 1 ∧ ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      if h : α < 2 then
        let a : Stable.Index := ⟨α,ha,h⟩
        (∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
          (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
          (N : Stable.MarkedPRM a P F) (X : Paths.Process S) (u : Paths.Field S),
          Stable.LocalWeakSolution N γ μ X u) ∧
        (∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (N : Stable.MarkedPRM a P F) {X : Paths.Process S} {u : Paths.Field S},
          Stable.LocalWeakSolution N γ μ X u →
          ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P,
            (∃ f : ℝ → ℝ≥0, Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) ∧
            ∀ f : ℝ → ℝ≥0, (Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) →
              let Γ := frontier {x | (f x : ℝ) = 0}
              ∀ I : Set ℝ, IsOpen I → I.OrdConnected → (Γ ∩ I).Nonempty →
                dimH (Γ ∩ I) = ENNReal.ofReal D) ∧
        ((∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (N : Stable.MarkedPRM a P F) {X Y : Paths.Process S} {u v : Paths.Field S},
          Stable.LocalWeakSolution N γ μ X u → Stable.LocalWeakSolution N γ μ Y v →
          ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ↔ D ≤ (3-α)/(α*(1-γ))-1)
      else
        (∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
          (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
          (W : WhiteNoise P F) (X : Paths.Process S) (u : Paths.Field S),
          Gaussian.WeakSolution W γ μ X u) ∧
        (∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (W : WhiteNoise P F) {X : Paths.Process S} {u : Paths.Field S},
          Gaussian.WeakSolution W γ μ X u →
          ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P,
            (∃ f : ℝ → ℝ≥0, Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) ∧
            ∀ f : ℝ → ℝ≥0, (Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) →
              let Γ := frontier {x | (f x : ℝ) = 0}
              ∀ I : Set ℝ, IsOpen I → I.OrdConnected → (Γ ∩ I).Nonempty →
                dimH (Γ ∩ I) = ENNReal.ofReal D) ∧
        ((∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (W : WhiteNoise P F) {X Y : Paths.Process S} {u v : Paths.Field S},
          Gaussian.WeakSolution W γ μ X u → Gaussian.WeakSolution W γ μ Y v →
          ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ↔ D ≤ (3-α)/(α*(1-γ))-1)

/-- The explicit comparison uses α on both sides, including the Gaussian endpoint. -/
theorem unified_iff_r29 : UnifiedV8.{w} ↔ PaperTheorem.{w} := by
  constructor
  · intro h α γ ha hu hg ht
    obtain ⟨D,hD,hD',all⟩ := h α γ ha hu hg ht
    refine ⟨D,hD,hD',?_⟩
    intro μ hm
    have claim := all μ hm
    by_cases hj : α < 2
    · rw [AtIndex,dite_eq_left hj]
      rw [dite_eq_left hj] at claim
      exact claim
    · have eq := le_antisymm hu (le_of_not_gt hj)
      subst α
      rw [AtIndex,dite_eq_right hj]
      rw [dite_eq_right hj] at claim
      exact claim
  · intro h α γ ha hu hg ht
    obtain ⟨D,hD,hD',all⟩ := h α γ ha hu hg ht
    refine ⟨D,hD,hD',?_⟩
    intro μ hm
    have claim := all μ hm
    by_cases hj : α < 2
    · rw [dite_eq_left hj]
      rw [AtIndex,dite_eq_left hj] at claim
      exact claim
    · have eq := le_antisymm hu (le_of_not_gt hj)
      subst α
      rw [dite_eq_right hj]
      rw [AtIndex,dite_eq_right hj] at claim
      exact claim

/-- The original unified theorem from the original separation theorem.
Existence, regularity, dimension and the inclusive critical side are proved. -/
theorem unified_of_separation_r29 (sep : SeparationV8.{w,w}) : UnifiedV8.{w} := by
  apply unified_iff_r29.mpr
  intro α γ ha hu hl ht
  obtain ⟨bounds,all⟩ := at_dimension_r29 sep ⟨ha,hu⟩ ⟨hl,ht⟩
  exact ⟨dimensionOf ⟨ha,hu⟩ ⟨hl,ht⟩,bounds.1,bounds.2,fun μ nz => (all μ nz).1⟩

/-- Final implication with only the original detection theorem as input. -/
theorem unified_r29 (det : DetectionV8.{r,d}) : UnifiedV8.{w} :=
  unified_of_separation_r29 (separation_r29 det)

theorem originals_r29 (det : DetectionV8.{r,d}) :
    SeparationV8.{w,v} ∧ UnifiedV8.{w} :=
  ⟨separation_r29 det,unified_r29 det⟩


section PhysicalLaws
open G23.JointLaw (Space)
open Unified.Couple
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

/-- The two terminal conclusions of physical detection, expressed on the
space carrying the realized law. The white field is generated by all white
noise readings. The marked field contains all measurable point counts and
is augmented by the null sets of that same probability measure. -/
def PhysicalDetectionR29 : Prop :=
  (∀ (γ : ℝ) (hg : 1/2 ≤ γ ∧ γ < 1),
    let σ := V8Critical.actualRho none γ hg
    ∀ (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{0} 2 γ (orderedKernel.{0} none hg) σ Φ G →
      scaling 2 γ + σ < 1 → ∀ μ : FM, μ ≠ 0 →
      ∃ (S : Space.{d}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
        Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y) ∧
  (∀ (a : Stable.Index) (γ : ℝ) (hg : 1/a.val ≤ γ ∧ γ < 1),
    let σ := V8Critical.actualRho (some a) γ hg
    ∀ (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{0} a.val γ (orderedKernel.{0} (some a) hg) σ Φ G →
      scaling a.val γ + σ < 1 → ∀ μ : FM, μ ≠ 0 →
      ∃ (S : Space.{d}) (N : Stable.MarkedPRM a S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
        Stable.LocalSolution N γ μ Y x ∧
          detected S.P (augment S.P (DS5.Detection.allCounts N)) Y)

/-- No condition on trials, meshes or growth is inserted. A proof of the
two realized-law conclusions is exactly the remaining original input. -/
theorem detection_branches_r29 : DetectionV8.{w,d} ↔ PhysicalDetectionR29.{d} := by
  constructor
  · intro det
    constructor
    · intro γ hg σ Φ G _ h μ nz
      have law := white_detection_iff.mp (detection_v8 det 2 γ ⟨by norm_num,le_rfl⟩ hg)
      have e := white_common.mp (CriticalDimensionV24.fixed_dimension.{w} none hg).2
      obtain ⟨S,m,P,ip,F,rc,fc,W,Y,x,sol,pos⟩ := law σ e h μ nz
      exact ⟨@Space.mk S m P ip F fc rc,W,Y,x,sol,pos⟩
    · intro a γ hg σ Φ G _ h μ nz
      have ha := And.intro a.property.1 a.property.2.le
      have law := (jump_detection_iff (a := a)).mp (detection_v8 det a.val γ ha hg)
      have e := (jump_common (a := a)).mp (CriticalDimensionV24.fixed_dimension.{w} (some a) hg).2
      obtain ⟨S,m,P,ip,F,rc,fc,N,Y,x,sol,pos⟩ := law σ e h μ nz
      exact ⟨@Space.mk S m P ip F fc rc,N,Y,x,sol,pos⟩
  · rintro ⟨whiteLaw,markedLaw⟩
    apply detection_selected_r29.mpr
    intro α γ ha hg strict μ nz
    apply (detected_iff nz).mpr
    rcases lt_or_eq_of_le ha.2 with lt|eq
    · let a : Stable.Index := ⟨α,ha.1,lt⟩
      obtain ⟨Φ,G,q,_,_,_,_,_,_,_,_,_,gap⟩ := fixed_witness_r29.{w} (some a) ha hg
      obtain ⟨S,N,Y,x,sol,pos⟩ := markedLaw a γ hg Φ G q (gap.mp strict) μ nz
      exact Or.inr ⟨a,rfl,S.Ω,S.m,S.P,S.prob,S.ℱ,S.rc,S.complete,N,Y,x,sol,pos⟩
    subst α
    obtain ⟨Φ,G,q,_,_,_,_,_,_,_,_,_,gap⟩ := fixed_witness_r29.{w} none ha hg
    obtain ⟨S,W,Y,x,sol,pos⟩ := whiteLaw γ hg Φ G q (gap.mp strict) μ nz
    exact Or.inl ⟨rfl,S.Ω,S.m,S.P,S.prob,S.ℱ,S.rc,S.complete,W,Y,x,sol,pos⟩

theorem originals_of_branches_r29 (laws : PhysicalDetectionR29.{d}) :
    SeparationV8.{w,v} ∧ UnifiedV8.{w} :=
  originals_r29 (detection_branches_r29.{w,d}.mpr laws)

end PhysicalLaws

end SHEUnified.OriginalSeparation
