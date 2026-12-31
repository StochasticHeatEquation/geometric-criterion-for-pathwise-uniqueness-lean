import Unified.Local16.VectorGrid

/-! Limiting a maximal estimate for outer events and passing to the
limit in the deterministic second-moment budget. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

variable {Q : Measure Ω}

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] in
theorem max_limit {X : ℕ → ℝ≥0 → Ω → E} {J : ℝ≥0 → Ω → E} {T : ℝ≥0} {ε : ℝ}
    {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ᵐ ω ∂Q, ∀ t ≤ T, Tendsto (fun n => X n t ω) atTop (𝓝 (J t ω)))
    (hx : ∀ n, Q {ω | ∃ t ≤ T, ε < ‖X n t ω‖} ≤ b n) (hb : Tendsto b atTop (𝓝 B)) :
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤ B := by
  let S := fun k : ℕ => {ω | ∀ n ≥ k, ∃ t ≤ T, ε < ‖X n t ω‖}
  have hs : Monotone S := fun _ _ h _ hw n hn => hw n (h.trans hn)
  refine le_trans (measure_mono_ae (t := ⋃ k, S k) ?_) ?_
  · filter_upwards [h] with ω hw
    rintro ⟨t,ht,he⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((hw t ht).norm.eventually (lt_mem_nhds he))
    exact mem_iUnion.mpr ⟨k,fun n hn => ⟨t,ht,hk n hn⟩⟩
  · rw [hs.measure_iUnion]
    refine iSup_le fun k => le_of_tendsto_of_tendsto tendsto_const_nhds hb ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (measure_mono (s := S k) (fun ω hw => hw n hn)).trans (hx n)

theorem energy_limit (a : Index) (hm : Measurable H) (M : Measure (Ω × Point))
    (hi : Integrable (fun z => ‖H z‖^2) M) :
    (∀ n, Integrable (fun z => ‖grid a H n z‖^2) M) ∧
    Tendsto (fun n => ∫ z, ‖grid a H n z‖^2 ∂M) atTop (𝓝 (∫ z, ‖H z‖^2 ∂M)) := by
  have hb (n) : ∀ᵐ z ∂M, ‖‖grid a H n z‖^2‖ ≤ 4 * ‖H z‖^2 := by
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (grid_bound a H n z) 2).trans_eq (by ring)
  have hg (n) : AEStronglyMeasurable (fun z => ‖grid a H n z‖^2) M :=
    (((grid_meas a hm n).norm).pow_const 2).aestronglyMeasurable
  exact ⟨fun n => (hi.const_mul 4).mono' (hg n) (hb n),
    tendsto_integral_of_dominated_convergence _ hg (hi.const_mul 4) hb
      (ae_of_all _ fun z => (grid_limit a H z).norm.pow 2)⟩

end Unified.Local16.Vector
