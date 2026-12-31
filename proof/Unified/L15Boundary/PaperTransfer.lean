import Unified.L15Boundary.TransferUse

/-! The event of the displayed success-transfer estimate does not mention
the starting event. Detection uses its intersection with that event. -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u w v

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a β K A D h c C : ℝ}
    {hq : 2 < q} {hk : 0 < K} (d : Trial P F q H a K A h)

/-- Raw success to the specified elapsed duration, before intersection. -/
def Trial.survives (c C : ℝ) : Set Ω :=
  {z | ∀ v : ℝ≥0, v ≤ 2-d.t →
    c * (h + v)^H ≤ d.mass (v+d.t) z ∧ d.M (v+d.t) z ≤ C}

def Trial.raw (c C : ℝ) : Ω → ℝ := (d.survives c C).indicator (fun _ => (1:ℝ))

theorem Trial.same_indicator (hc : 0 < c) (hh : 0 < h)
    (off : ∀ᵐ z ∂P, z ∉ d.cut → d.M d.t z = 0) (C : ℝ) :
    d.hit c C =ᵐ[P] d.raw c C := by
  filter_upwards [off,d.dom d.t ⟨le_rfl,d.time⟩] with z hz hd
  by_cases hs : z ∈ d.survives c C
  · have member : z ∈ d.cut := by
      by_contra no
      have lower := (hs 0 (show (0 : ℝ≥0) ≤ 2-d.t from bot_le)).1
      simp only [NNReal.coe_zero,add_zero,zero_add] at lower
      exact (mul_pos hc (Real.rpow_pos_of_pos hh H)).not_ge
        (lower.trans (hd.trans (hz no).le))
    have win : z ∈ d.success c C := ⟨member,hs⟩
    rw [Trial.hit,Trial.raw,Set.indicator_of_mem win,Set.indicator_of_mem hs]
  · have miss : z ∉ d.success c C := fun hz => hs hz.2
    rw [Trial.hit,Trial.raw,Set.indicator_of_notMem miss,Set.indicator_of_notMem hs]

/-- The uncut conditional inequalities of success-transfer. The separate
zero-start identity is part of the restart, not a probability hypothesis. -/
def Stage.paper (E : Stage.{u,w} q H a β K A D hq hk) (c₁ C₁ c₂ C₂ : ℝ) : Prop :=
  letI := E.m
  letI := E.pr
  ∀ s i,
    let r := E.d s i
    (∀ᵐ z ∂E.P, z ∉ r.cut → r.M r.t z = 0) ∧ MeasurableSet (r.survives c₁ C₁) ∧
      ∀ᵐ z ∂E.P, c₂ * r.M r.t z ≤ E.P[r.raw c₁ C₁ | E.F r.t] z ∧
        E.P[r.raw c₁ C₁ | E.F r.t] z ≤ C₂ * r.M r.t z

theorem Stage.to_transfer (E : Stage.{u,w} q H a β K A D hq hk)
    {c₁ C₁ c₂ C₂ : ℝ} (hc : 0 < c₁) (est : E.paper c₁ C₁ c₂ C₂) :
    E.transfer c₁ C₁ c₂ C₂ := by
  letI := E.m
  letI := E.pr
  intro s i
  let r := E.d s i
  obtain ⟨off,me,bounds⟩ := est s i
  have mc : MeasurableSet r.cut := E.F.le r.t _ r.mc
  have equal : E.P[r.hit c₁ C₁ | E.F r.t] =ᵐ[E.P] E.P[r.raw c₁ C₁ | E.F r.t] :=
    condExp_congr_ae (r.same_indicator hc E.hh off C₁)
  refine ⟨mc.inter me,?_⟩
  change ∀ᵐ z ∂E.P, c₂ * r.M r.t z ≤ E.P[r.hit c₁ C₁ | E.F r.t] z ∧
    E.P[r.hit c₁ C₁ | E.F r.t] z ≤ C₂ * r.M r.t z
  filter_upwards [equal,bounds] with z e b
  rw [e]
  exact b

set_option maxHeartbeats 2400000 in
/-- Use the actual c₀/2 of the growth argument. The five transfer constants
are fixed before all stages. The same thresholds work on both signs and
for every regularization allowed in the family, including every law. -/
theorem detection_from_paper {ι : Type v}
    (ha : 0 < a) (hH : a < H) (gap : q * H < β)
    (E : ι → Stage.{u,w} q H a β K A D hq hk)
    {c₀ C₁ c₂ C₂ s : ℝ} (hc : 0 < c₀) (hC : 0 < C₁)
    (hc' : 0 < c₂) (hC' : 0 < C₂) (hs : 0 < s)
    (st : ∀ j, (E j).h < s → (E j).paper (c₀/2) C₁ c₂ C₂) :
    0 < c₀/2 ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ ≤ 1/8 ∧ δ < s ∧
      ∀ j, (E j).h ≤ δ →
        (E j).transfer (c₀/2) C₁ c₂ C₂ ∧ (E j).both (c₀/2) C₁ L := by
  have hc₁ := half_pos hc
  obtain ⟨L,r,hL,hr,small,applyMoment⟩ :=
    detection_moment.{u,w} (A := A) (D := D) hq ha hH gap hk hc₁
  have short : min r (s/2) < s := lt_of_le_of_lt (min_le_right ..) (half_lt_self hs)
  refine ⟨hc₁,hC,hc',hC',L,min r (s/2),hL,lt_min hr (half_pos hs),
    (min_le_left ..).trans small,short,?_⟩
  intro j hj
  have out := (E j).to_transfer hc₁ (st j (lt_of_le_of_lt hj short))
  refine ⟨out,?_⟩
  let X := E j
  letI := X.m
  letI := X.pr
  letI := X.fc
  letI := X.rc
  letI : Fintype (labels X.h) := (finite_labels X.hh).fintype
  intro sign
  exact applyMoment X.h X.hh (le_min_iff.mp hj).1 X.α X.hα X.uα C₁ (X.d sign)
    (X.time sign) (X.centre sign) (X.tests sign) (fun i => (out sign i).1)
    (X.common sign (c₀/2) C₁ (fun i => (out sign i).1)) (X.pack sign)

end SHEUnified.PairFive.Repair
