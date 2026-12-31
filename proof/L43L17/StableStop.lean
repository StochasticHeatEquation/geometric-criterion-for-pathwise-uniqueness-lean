import L43L17.Stopped
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

omit m in
/-- Truncation on the physical point measure and the compensation measure
uses the same upper endpoint. No extra measurability of a stopped field
is needed for this pathwise identity of the defining primitives. -/
theorem prefix_charge {f : Ω × Point → ℝ}
    (zero : ∀ z (p : Point), p.1 = 0 → f (z,p) = 0) (τ : Ω → ℝ≥0)
    (z : Ω) (t : ℝ≥0) (N : Measure Point) (A : Set Point) (n : ℕ) :
    (∫ p in A ∩ {p : Point | p.1 ≤ t},
      clipMark n (Stable.stopped (fun w => ↑(τ w)) f (z,p)) ∂N) =
    ∫ p in A ∩ {p : Point | p.1 ≤ min (τ z) t}, clipMark n (f (z,p)) ∂N := by
  let B := {p : Point | p.1 ≤ τ z}
  have mb : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  have e : (fun p => clipMark n (Stable.stopped (fun w => ↑(τ w)) f (z,p))) =
      B.indicator (fun p => clipMark n (f (z,p))) := by
    funext p
    by_cases hp : p.1 = 0
    · simp [Stable.stopped,untilSet,indicator,hp,zero z p hp,clipMark]
    have ht : 0 < p.1 := pos_of_ne_zero hp
    unfold Stable.stopped
    by_cases he : p.1 ≤ τ z
    · have mem : (z,p) ∈ untilSet (fun w => ↑(τ w)) := ⟨ht,WithTop.coe_le_coe.mpr he⟩
      rw [indicator_of_mem mem,indicator_of_mem (show p ∈ B from he)]
    · have mem : (z,p) ∉ untilSet (fun w => ↑(τ w)) :=
        fun h => he (WithTop.coe_le_coe.mp h.2)
      rw [indicator_of_notMem mem,indicator_of_notMem (show p ∉ B from he)]
      simp [clipMark]
  rw [e,integral_indicator mb,Measure.restrict_restrict mb]
  have he : B ∩ (A ∩ {p : Point | p.1 ≤ t}) = A ∩ {p : Point | p.1 ≤ min (τ z) t} := by
    ext p
    simp only [B,mem_inter_iff,mem_ofPred_eq,le_min_iff]
    tauto
  rw [he]

theorem prefix_integral {D : MarkedPRM α P F} {f : Ω × Point → ℝ}
    (hi : Stable.IsIntegral D (fun z p => f (z,p)) I)
    (zero : ∀ z (p : Point), p.1 = 0 → f (z,p) = 0) (τ : Ω → ℝ≥0) :
    Stable.IsIntegral D (fun z p => Stable.stopped (fun w => ↑(τ w)) f (z,p))
      (fun t z => I (min (τ z) t) z) := by
  intro T ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi T ε he)
    (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro z ⟨t,ht,hx⟩
  refine ⟨min (τ z) t,(min_le_right (τ z) t).trans ht,?_⟩
  unfold primitive at hx ⊢
  rw [prefix_charge zero τ z t (D.N z),prefix_charge zero τ z t (intensity α)] at hx
  exact hx

open FarPair
variable [F.IsComplete P]

theorem stable (e : Label P F q H a K C c h) (D : MarkedPRM α P F)
    (same : ∀ v ∈ Icc e.t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ),
      Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2) ∧
      (∀ z t y, t ∉ Ioc e.t v → g z t y = 0) ∧
      (∀ᵐ z ∂P.prod (ds.prod (volume : Measure ℝ)),
        z.2.1 ∈ Ioc e.t v → z.2.2 ∉ e.J z.2.1 → g z.1 z.2.1 z.2.2 = 0) ∧
      (∀ᵐ z ∂P, clk α g v z < ∞) ∧ Compensated D (mark g) J ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + (J r z - J e.t z)) :
    OnStable e D := by
  intro v hv
  obtain ⟨g,J,mg,hg,hs,fin,hj,eq⟩ := same v hv
  refine ⟨g,mg,hg,hs,fin,fun n _ => ?_⟩
  let τ := cut (clk α g) v n
  have zero : ∀ z (p : Point), p.1 = 0 → mark g (z,p) = 0 := by
    intro z p ht
    have h₀ : p.1 ∉ Ioc e.t v := fun hm => (not_lt_of_ge (show p.1 ≤ e.t by simp [ht])) hm.1
    simp [mark,hg z _ _ h₀]
  refine ⟨_,prefix_integral hj.isIntegral zero τ,?_⟩
  filter_upwards [eq] with z hz r hr hle
  change r ≤ τ z at hle
  simpa only [min_eq_right hle,min_eq_right (hr.1.trans hle)] using hz r hr

end DS5.RealRows.Same43
