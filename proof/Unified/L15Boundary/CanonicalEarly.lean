import Unified.L15Boundary.CanonicalSelector
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Gate09
open SHEUnified.Group19.Killed (Right FixedPull)
open Unified.DotTakeover.Zoom (flag)
namespace SHEUnified.PairFive.Separate.Canonical
universe u w
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 540
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {k β L b c C h q H a K A d R p₀ : ℝ}
  {N J : ℕ} {hh : 0 < h} {E : Type}
  {fut : ℝ≥0 → Ω → E} {θ η : Ω → Ω} {δ : Ω → State} {D : Set Ω}
  {p r n : Trial P F q H a K A h} {L₀ : ℝ≥0}

/-- All properties before constructing either stopped trial. Here p is
the selector. D is chosen by the early estimate. -/
structure Early (p : Trial P F q H a K A h) (D : Set Ω) (X : Paths.Process Ω)
    (fut : ℝ≥0 → Ω → E) (θ η : Ω → Ω) (δ : Ω → State) (k d p₀ : ℝ) (L₀ : ℝ≥0) : Prop where
  swap : Swap P F p.t (fut p.t) D (η ⁻¹' D) θ η
  maps : MapsTo θ D (η ⁻¹' D)
  right : Function.RightInverse η θ
  inverse : QuasiMeasurePreserving η P P
  forward : QuasiMeasurePreserving θ P P
  keep : ∀ᵐ z ∂P, p.w (θ z) = p.w z
  density : TestDensity P D θ L₀
  onCut : ∀ᵐ z ∂P, z ∈ D → X p.t (θ z) = X p.t z + δ z ∧
    d*h^a ≤ total (δ z) ∧ total (δ z) ≤ A*h^a ∧ Profile p.x k A h (δ z) (X p.t z)
  prob : ∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag D | F (p.t-h.toNNReal)] z

/-- Remaining post-selection path data. The backward trial only has to
read the forward masses at the inverse point. No gate, density, swap,
or start-of-tube conditional expectation is supplied. -/
structure Stopped (p : Trial P F q H a K A h) (D : Set Ω) (X : Paths.Process Ω)
    (θ η : Ω → Ω) (δ : Ω → State) (J : ℕ) (r n : Trial P F q H a K A h) : Prop where
  time : r.t = p.t
  endpoint : n.t = p.t
  centre : r.x = p.x
  other : n.x = p.x
  wt : r.w =ᵐ[P] p.w
  wt' : n.w =ᵐ[P] p.w
  cut : r.cut = D
  image : n.cut = η ⁻¹' D
  gap : ∀ᵐ z ∂P, ∀ v : ℝ≥0, v ≤ 2-r.t → r.M (v+r.t) z = gapAt r.cut X r.t θ id v z
  mate : ∀ᵐ z ∂P, ∀ v ∈ Icc r.t 2, n.M v z = r.M v (η z)
  live : Right P r.t 2 r.mass
  dead : Right P r.t 2 n.mass
  pull : FixedPull P r.cut θ r.t 2 n.mass r.mass
  first : FirstTest.{u,w} r δ J
  second : ∃ Ξ : Type w, n.KilledAt Ξ

theorem Early.edit (e : Early p D X fut θ η δ k d p₀ L₀)
    (pair : Stopped.{u,w} p D X θ η δ J r n) :
    EditsAt r n X fut θ η δ d := by
  have back : ∀ᵐ z ∂P, ∀ v : ℝ≥0, v ≤ 2-n.t →
      n.M (v+n.t) z = gapAt n.cut X n.t id η v z := by
    filter_upwards [e.inverse.ae pair.gap,pair.mate] with z hg hm
    intro v hv
    have tn : n.t = r.t := pair.endpoint.trans pair.time.symm
    rw [tn] at hv ⊢
    have ok : v+r.t ∈ Icc r.t 2 :=
      ⟨le_add_self,by exact (le_tsub_iff_right r.time).mp hv⟩
    rw [hm _ ok,hg v hv,pair.image,pair.cut]
    unfold gapAt afterCut
    by_cases hz : η z ∈ D
    · have h' : z ∈ η ⁻¹' D := hz
      simp only [indicator_of_mem hz,indicator_of_mem h',id_eq,e.right z]
    · have h' : z ∉ η ⁻¹' D := hz
      simp only [indicator_of_notMem hz,indicator_of_notMem h']
  refine ⟨?_,?_,⟨?_,?_,pair.gap⟩,back,pair.live,pair.dead,pair.pull⟩
  · rw [pair.time,pair.cut,pair.image]
    exact e.swap
  · rw [pair.cut,pair.image]
    exact e.maps
  · filter_upwards [ae_restrict_mem (F.le _ _ r.mc),ae_restrict_of_ae e.onCut] with z hz h
    rw [pair.time]
    exact (h (pair.cut ▸ hz)).1
  · filter_upwards [ae_restrict_mem (F.le _ _ r.mc),ae_restrict_of_ae e.onCut] with z hz h
    exact ⟨(h (pair.cut ▸ hz)).2.1,(h (pair.cut ▸ hz)).2.2.1⟩

theorem Early.ready (e : Early p D X fut θ η δ k d p₀ L₀)
    (pair : Stopped.{u,w} p D X θ η δ J r n) (mesh : h = s J) (small : h ≤ 1/8) :
    Before.{u,w} r n X θ fut k d p₀ J ∧ TestDensity P r.cut θ L₀ ∧
    (∀ᵐ z ∂P.restrict r.cut, r.w (θ z) = r.w z) ∧
    (∃ Ξ : Type w, r.KilledAt Ξ) ∧ (∃ Ξ : Type w, n.KilledAt Ξ) := by
  refine ⟨⟨⟨η,δ,e.edit pair,?_,pair.first.mean mesh small⟩,?_⟩,
    pair.cut.symm ▸ e.density,?_,pair.first.killed,pair.second⟩
  · filter_upwards [ae_restrict_mem (F.le _ _ r.mc),ae_restrict_of_ae e.onCut] with z hz h
    rw [pair.time,pair.centre]
    exact (h (pair.cut ▸ hz)).2.2.2
  · refine gate_trim (p:=p) e.swap.forward.cut e.prob r pair.time
      (pair.wt.mono fun _ h hw => h ▸ hw) ?_
    exact ae_of_all _ fun z hz => pair.cut.symm ▸ hz
  · apply ae_restrict_of_ae
    filter_upwards [pair.wt,e.forward.ae pair.wt,e.keep] with z hv ht hw
    exact ht.trans (hw.trans hv.symm)

end SHEUnified.PairFive.Separate.Canonical

