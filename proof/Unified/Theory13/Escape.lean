import Unified.Theory13.Mass

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Unified.Theory13
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℕ → Ω → ℝ} {E : ℕ → Set Ω} {R : ℕ → ℝ} {s : ℝ}

/-- The hit event need not be measurable for this outer-probability estimate. -/
theorem no_escape (hR : ∀ n, 0 < R n) (hu : ∀ b : ℝ, ∃ n, b < R n)
    (hh : ∀ n, E n ⊆ {ω | R n ≤ S n ω}) (hp : ∀ n, 0 ≤ᵐ[P] S n)
    (hi : ∀ n, Integrable (S n) P ∧ (∫ ω, S n ω ∂P) ≤ s) :
    P (⋂ n, E n) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
  by_contra h
  have hpos := lt_of_le_of_ne (measureReal_nonneg (μ := P) (s := ⋂ n, E n)) (Ne.symm h)
  obtain ⟨n, hn⟩ := hu (s / P.real (⋂ n, E n))
  have he := (measureReal_mono (iInter_subset E n) (measure_ne_top P _)).trans
    (exit_bound (hR n) (hh n) (hp n) (hi n).1 (hi n).2)
  exact (not_lt_of_ge ((le_div_iff₀ (hR n)).mp he)) (by
    rw [mul_comm]
    exact (div_lt_iff₀ hpos).mp hn)

/-- Construct the unstopped terminal mass, using only consistency on paths
not hitting the lower level. Fatou requires no uniform integrability. -/
theorem unstop (hR : ∀ n, 0 < R n) (hu : ∀ b : ℝ, ∃ n, b < R n)
    (hh : ∀ n, E n ⊆ {ω | R n ≤ S n ω}) (hp : ∀ n ω, 0 ≤ S n ω)
    (hm : ∀ n, Measurable (S n))
    (hi : ∀ n, Integrable (S n) P ∧ (∫ ω, S n ω ∂P) ≤ s)
    (hc : ∀ᵐ ω ∂P, ∀ n, ω ∉ E n → ∀ k ≥ n, S k ω = S n ω) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ Integrable X P ∧
      (∫ ω, X ω ∂P) ≤ s ∧
      (∀ᵐ ω ∂P, (∃ n, ω ∉ E n) ∧ ∀ n, ω ∉ E n → X ω = S n ω) := by
  have he : ∀ᵐ ω ∂P, ω ∉ ⋂ n, E n :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using no_escape hR hu hh (fun n => ae_of_all _ (hp n)) hi)
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (S n ω)
  have hf (n) : Measurable (f n) := (hm n).ennreal_ofReal
  let X (ω : Ω) := liminf (fun n => f n ω) atTop
  have hx : Measurable X := Measurable.liminf hf
  have hs : 0 ≤ s := (integral_nonneg (hp 0)).trans (hi 0).2
  have hb : (∫⁻ ω, X ω ∂P) ≤ ENNReal.ofReal s := by
    refine (lintegral_liminf_le (u := atTop) hf).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n => ?_))
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hi n).2
  have hfin := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun ω => (X ω).toReal, hx.ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top hx.aemeasurable hfin, ?_, ?_⟩
  · rw [integral_toReal hx.aemeasurable (ae_lt_top hx hfin)]
    simpa only [ENNReal.toReal_ofReal hs] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  · filter_upwards [he, hc] with ω hw hcons
    refine ⟨by simpa only [mem_iInter, not_forall] using hw, fun n hn => ?_⟩
    have ht : Tendsto (fun k => f k ω) atTop (𝓝 (f n ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      simp [f, hcons n hn k hk]
    have hX : X ω = f n ω := ht.liminf_eq
    rw [hX]
    exact ENNReal.toReal_ofReal (hp n ω)

#print axioms no_escape
#print axioms unstop
end Unified.Theory13
