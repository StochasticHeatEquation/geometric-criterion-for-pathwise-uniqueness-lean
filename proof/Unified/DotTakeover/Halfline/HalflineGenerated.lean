import Unified.DotTakeover.Halfline.HalflineKilledMild
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed
variable {H : Set ℝ} {d : ℝ} (p : Scheme) (β : FiniteMeasure ℝ)
theorem killed_field_outside (M : Tape) (t x : ℝ) (hx : x ∉ H) :
    killedField H d p β M t x = 0 := by
  have e : weight H d p.C (t,x) = 0 := by
    funext q
    simp [weight,killed,hx]
  have h (j : ℕ) : killedIter H d p β j M t x = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [killedIter,step,kernel,e,markedSeed,start,killed,hx]
  unfold killedField
  simp_rw [h]
  exact ciSup_const

open SHEClosed.Actual.Limit ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)

theorem killed_history_past (mh : MeasurableSet H) {ν : Measure Point} (hν : Boxes k ν)
    {T s : ℝ≥0} (h : s ≤ T) :
    (history k ν s : Measure Point).restrict (earlierH H s) =
      (history k ν T : Measure Point).restrict (earlierH H s) := by
  have h' := congrArg (fun m : Measure Point => m.restrict {z : Point | z.2.1 ∈ H}) (history_past hν h)
  have mh' : MeasurableSet {z : Point | z.2.1 ∈ H} := (measurable_fst.comp measurable_snd) mh
  rw [Measure.restrict_restrict mh',Measure.restrict_restrict mh', inter_comm] at h'
  exact h'

theorem killed_generated_at {σ : FiniteMeasure ℝ} (hu : p.A = univ)
    (side : H = Ioi d ∨ H = Iio d) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {ω : Ω} (hν : Boxes k (observed D L ω)) {s T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (ht : 0 < s) (h : s ≤ T) (x : ℝ) :
    (killedGenerated (H:=H) (d:=d) p β D L s ω x : ℝ) =
      killedField H d p β (history k (observed D L ω) T) s x := by
  rw [killedGenerated,killed_field_past p β (open_side side).measurableSet
      (killed_history_past (open_side side).measurableSet hν h) (NNReal.coe_pos.mpr ht),
    Real.coe_toNNReal _ (actual_killed_domination p hu side hb hle hs ((s:ℝ),x)).1]

theorem killed_generated_outside (t : ℝ≥0) (ω : Ω) (x : ℝ) (hx : x ∉ H) :
    killedGenerated (H:=H) (d:=d) p β D L t ω x = 0 := by
  unfold killedGenerated
  rw [killed_field_outside p β _ _ _ hx]
  simp

theorem actual_generated_order {σ : FiniteMeasure ℝ} (hu : p.A = univ)
    (side : H = Ioi d ∨ H = Iio d) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∀ x,
      (killedGenerated (H:=H) (d:=d) p β D L t ω x : ℝ) ≤
      generated D L p σ 0 t ω x := by
  filter_upwards [(boxes D L).1,sparse_history D L] with ω hw hs t ht x
  rw [killed_generated_at p β D L hu side hb hle hw (hs t) ht le_rfl x,
    generated_at_nonneg D L p σ le_rfl hw (hs t) ht le_rfl x]
  exact (actual_killed_domination p hu side hb hle (hs t) ((t:ℝ),x)).2

#print axioms killed_generated_at
#print axioms killed_generated_outside
#print axioms actual_generated_order
end SHEClosed.Actual.Takeover.Halfline
