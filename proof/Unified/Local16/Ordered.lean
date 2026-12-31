import Unified.Local16.Mass
import Unified.Local16.Order

/-! Candidate mass-change-proof, r2287 finding 73841. Subtract jump sizes
for the very same driving atom. The density order is derived from
simultaneous measure order and predictability on this PRM's filtration. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

def massDifference (X Y : Paths.Process Ω) (ω : Ω) (t : ℝ≥0) :=
  ((X t ω).mass : ℝ) - ((Y t ω).mass : ℝ)

def regularGap (A : Set ℝ) (ξ γ : ℝ) (u v : Paths.Field Ω) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  shifted A ξ γ y (u s ω y) - shifted A ξ γ y (v s ω y)

omit m in
theorem massDifference_jump {ω : Ω} (hx : IsCadlag (fun t => X t ω))
    (hy : IsCadlag (fun t => Y t ω)) {t : ℝ≥0} (ht : 0 < t) :
    massDifference X Y ω t - Function.leftLim (massDifference X Y ω) t =
      massJump X ω t - massJump Y ω t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := ℝ))
  have he := ((hm.tendsto _).comp (hx.tendsto_nhdsLT_leftLim t)).sub
    ((hm.tendsto _).comp (hy.tendsto_nhdsLT_leftLim t))
  rw [leftLim_eq_of_tendsto (f := massDifference X Y ω) he]
  simp only [massDifference,massJump,Function.comp_apply]
  ring

omit m in
theorem regular_gap_bounds (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    {y : ℝ} {s : ℝ≥0} {ω : Ω} (ho : (v s ω y : ℝ) ≤ u s ω y) :
    0 ≤ regularGap A ξ γ u v ω s y ∧
      regularGap A ξ γ u v ω s y ≤ shifted A ξ γ y (u s ω y) := by
  have hh := (shifted_increment A y hξ hγ hγ' (NNReal.coe_nonneg (v s ω y))).1
  have hz : shifted A ξ γ y 0 = 0 := by simp [shifted]
  rw [hz, sub_zero] at hh
  exact ⟨(shifted_increment A y hξ hγ hγ' ho).1, sub_le_self _ hh⟩

/-- Same PRM in both equations. The constant tests are obtained through
compact smooth approximation in mass_jumps. In particular there is no
independence assumption between the two coefficient fields. -/
theorem ordered_mass_jumps [F.IsComplete P] (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, let M := massDifference X Y ω;
      (∀ p : Point, D.N ω {p} ≠ 0 →
        M p.1 - Function.leftLim M p.1 = p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1) ∧
      (∀ t : ℝ≥0, 0 < t → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        M t - Function.leftLim M t = 0) ∧
      (∀ t : ℝ≥0, 0 < t → Function.leftLim M t ≤ M t) := by
  have hγ0 := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hγ.1
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag,mass_jumps hx,mass_jumps hy,
    atom_order D hx.paths hy.paths ho,D.all_atoms_positive,hzero] with ω hX hY hu hv hw hp hz
  intro M
  have hj (p : Point) (h : D.N ω {p} ≠ 0) :
      M p.1 - Function.leftLim M p.1 = p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1 := by
    have ht : 0 < p.1 := by
      apply pos_of_ne_zero
      intro he
      have hs : {p} ⊆ {q : Point | q.1 = 0} := singleton_subset_iff.mpr he
      exact h (measure_mono_null hs hz)
    unfold M
    rw [massDifference_jump hX hY ht, hu.1 p h ht, hv.1 p h ht, regularGap, mul_sub]
  have hn (t : ℝ≥0) (ht : 0 < t) (he : ∀ p : Point, p.1 = t → D.N ω {p} = 0) :
      M t - Function.leftLim M t = 0 := by
    unfold M
    rw [massDifference_jump hX hY ht, hu.2 t ht he, hv.2 t ht he, sub_zero]
  refine ⟨hj,hn,fun t ht => sub_nonneg.mp ?_⟩
  by_cases he : ∀ p : Point, p.1 = t → D.N ω {p} = 0
  · exact (hn t ht he).ge
  push Not at he
  obtain ⟨p,rfl,hp'⟩ := he
  rw [hj p hp']
  exact mul_nonneg (hp p hp').le (regular_gap_bounds (A := A) (u := u) (v := v)
    (s := p.1) (ω := ω) (y := p.2.1) hξ hγ0 hγ.2.le (hw p hp')).1

end Unified.Local16
