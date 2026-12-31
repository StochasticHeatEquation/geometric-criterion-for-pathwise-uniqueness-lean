import Unified.Local16.Relative

/-! Identify each actual jump of the log mass density under its own bias.
A deterministic positive lower level is not assumed. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem log_mass_jumps (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, let L := fun t => Real.log (ratio X Y d t ω);
      L 0 = 0 ∧
      (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
        L p.1 - Function.leftLim L p.1 =
          Real.log (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1)) ∧
      (∀ t : ℝ≥0, 0 < t → t ≤ T → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
        L t = Function.leftLim L t) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim L t ≤ L t := by
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hv := lower_root hξ hγ hx hy ho hu
  filter_upwards [(mass_bias hA hx hy hu hv ho hd he T).2.1,
    relative_under_bias hA hξ hγ hx hy hu ho hd he T,
    (ratio_paths hx hy 1).filter_mono hac.ae_le,
    (ordered_mass_jumps hξ hγ hx hy ho).filter_mono hac.ae_le,
    (ratio_initial hx hy hd he).filter_mono hac.ae_le,
    D.all_atoms_positive.filter_mono hac.ae_le] with ω hw hj hc hm h₀ hmark
  intro L
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  have hp (t) (ht : t ≤ T) := div_pos (hb.trans_le (hl t ht).2) hd
  have hl' (t) (ht : 0 < t) (hT : t ≤ T) :
      Function.leftLim L t = Real.log (Function.leftLim (massDifference X Y ω) t / d) := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact leftLim_eq_of_tendsto (((hk.tendsto_nhdsLT_leftLim t).div_const d).log (hp t hT).ne')
  refine ⟨by simp [L,h₀],?_,?_,?_⟩
  · intro p h ht hT
    have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [hl' _ ht hT]
    unfold L
    have hr := mul_nonneg (hmark p h).le
      (relative_nonneg (A := A) (ξ := ξ) (γ := γ) (X := X) (Y := Y) (u := u) (v := v) ω p.1 p.2.1)
    rw [hj.2 p h ht hT,leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
      ((hk.tendsto_nhdsLT_leftLim p.1).div_const d),
      Real.log_mul (hp p.1 hT).ne' (add_pos_of_pos_of_nonneg zero_lt_one hr).ne',add_sub_cancel_left]
  · intro t ht hT h
    rw [hl' _ ht hT,← sub_eq_zero.mp (hm.2.1 t ht h)]
    rfl
  · intro t ht hT
    rw [hl' _ ht hT]
    exact Real.log_le_log (hp t hT) (div_le_div_of_nonneg_right (hm.2.2 t ht) hd.le)

end Unified.Local16
