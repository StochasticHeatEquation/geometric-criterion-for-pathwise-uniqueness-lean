import DS5Trim

/-! The two sides use the original cut weights divided by h^a.
    Positive part changes them only on a null set. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}

open DS5.Detection
abbrev Entry (P : Measure Ω) (X : Paths.Process Ω) (c H : ℝ) (L : ℝ≥0) :=
  Dot03Separation.Edit P (massTwo X) (c*(1/2:ℝ)^H) L

structure Invariant (p n : Trial P F q H a K A h) (θ : Ω → Ω) (L : ℝ≥0) : Prop where
  dom : (P.restrict p.cut).map θ ≤ (L:ℝ≥0∞) • P
  weight : n.w =ᵐ[P] p.w
  fixed : ∀ᵐ x ∂P.restrict p.cut, p.w (θ x) = p.w x

structure Match (p n : Trial P F q H a K A h) (θ : Ω → Ω) (C : ℝ)
    (e : Entry P X c H L) : Prop where
  same : e.T = θ
  sub : e.C ⊆ p.cut
  event : e.plus ⊆ p.success c C
  pos : e.wp =ᵐ[P] fun x => p.w x / h^a * p.hit c C x
  neg : e.wm =ᵐ[P] fun x => n.w x / h^a * n.hit c C x

theorem weigh {w : Ω → ℝ} (hh : 0 < h) (weights : p.w =ᵐ[P] w)
    (hs : S =ᵐ[P] p.cut) :
    (S ∩ p.success c C).indicator (fun x => max 0 (w x / h^a)) =ᵐ[P]
      fun x => p.w x / h^a * p.hit c C x := by
  filter_upwards [p.wb,weights,hs] with x hx hw he
  by_cases win : x ∈ p.success c C
  · rw [indicator_of_mem (show x ∈ S ∩ p.success c C from ⟨he.mpr win.1,win⟩),
      ← hw,max_eq_right (div_nonneg hx.1 (Real.rpow_nonneg hh.le _)),
      Trial.hit,indicator_of_mem win,mul_one]
  · simp [win,Trial.hit]

theorem match_one (hh : 0 < h) (input : Invariant p n θ L)
    (cuts : CutResult p n X θ c C U V) (sw : Swap P F p.t N p.cut n.cut θ η)
    (maps : MapsTo θ p.cut n.cut) : ∃ e : Entry P X c H L, Match p n θ C e := by
  obtain ⟨d⟩ := trim sw maps
  have law : (P.restrict d.left).map θ ≤ (L:ℝ≥0∞) • P := by
    rw [Measure.restrict_congr_set d.el]; exact input.dom
  have into : ∀ᵐ y ∂(P.restrict d.left).map θ, y ∈ d.right := by
    apply (ae_map_iff (p := fun y => y ∈ d.right) sw.map.aemeasurable d.mr).mpr
    exact (ae_restrict_mem d.ml).mono fun _ hx => d.bij.mapsTo hx
  obtain ⟨g,mg,hg,sg,eq⟩ := density_of_bound law d.mr into
  let w := fun x => max 0 (p.w x / h^a)
  have mw : Measurable p.w := p.wm.mono (F.le _) le_rfl
  have keep : ∀ᵐ x ∂P.restrict d.left, w (θ x) = w x ∧
      (θ x ∈ d.right ∩ n.success c C ↔ x ∈ d.left ∩ p.success c C) := by
    rw [Measure.restrict_congr_set d.el]
    have l : ∀ᵐ x ∂P.restrict p.cut, x ∈ d.left := by
      rw [← Measure.restrict_congr_set d.el]; exact ae_restrict_mem d.ml
    filter_upwards [l,cuts.pull,input.fixed] with x hx he hw
    refine ⟨by simp only [w,hw],?_⟩
    have r := d.bij.mapsTo hx
    by_cases hn : θ x ∈ n.success c C <;> by_cases hp : x ∈ p.success c C <;>
      simp [hn,hp,r,hx,Trial.hit] at he ⊢
  have rise : ∀ᵐ x ∂P.restrict d.left, x ∈ d.left ∩ p.success c C →
      massTwo X x + c * (1/2:ℝ)^H ≤ massTwo X (θ x) := by
    filter_upwards [ae_restrict_of_ae cuts.gain] with x hx
    intro win
    have e := hx (indicator_of_mem win.2 _)
    simp only [massTwo,DS5.Cut.total_mass]
    linarith
  let e : Entry P X c H L :=
    ⟨d.left,d.right,d.left ∩ p.success c C,d.right ∩ n.success c C,θ,w,g,
      d.ml,d.mr,d.ml.inter cuts.first,d.mr.inter cuts.second,inter_subset_left,
      inter_subset_left,d.bij,sw.map.aemeasurable,measurable_const.max (mw.div_const _),
      fun x => le_max_left ..,mg,hg,sg,eq,keep,rise⟩
  exact ⟨e,rfl,d.sl,inter_subset_right,weigh hh EventuallyEq.rfl d.el,
    weigh hh input.weight d.er⟩

#print axioms weigh
#print axioms match_one
end DS5.Grid
