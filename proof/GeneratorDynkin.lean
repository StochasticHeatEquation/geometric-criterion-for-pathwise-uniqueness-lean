import RateBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

variable {D : Finset ℤ} {l α ε ξ γ : ℝ} {e x w : State} {κ : Measure ℝ}
    {X : ℝ → Ω → State}


abbrev ForwardLocal (P : Measure Ω) (F : Filtration ℝ≥0 m) (D : Finset ℤ)
    (l ξ γ α : ℝ) (e w : State) (T : ℝ) (X : ℝ → Ω → State) :=
  LocalExp P F (fun s ω => logRate D l α e (exponent ξ γ α) (X s ω) w)
    (fun s ω => laplace D l (X s ω) w) T

abbrev DualLocal (P : Measure Ω) (F : Filtration ℝ≥0 m) (D : Finset ℤ)
    (l α ε : ℝ) (κ : Measure ℝ) (e x : State) (T : ℝ) (V : ℝ → Ω → State) :=
  LocalExp P F (fun s ω => logRate D l α e (truncated κ ε) x (V s ω))
    (fun s ω => laplace D l x (V s ω)) T

theorem forward_dynkin (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hw : ∀ i ∈ D, 0 ≤ w i)
    (h : Law P D T X) (hm : Moment P T X (forwardSize D l ξ γ α))
    (r : ForwardLocal P F D l ξ γ α e w T X)
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in Ioc a b, ∫ ω, action D l α e (exponent ξ γ α) (X s ω) w ∂P) =
      (∫ ω, laplace D l (X b ω) w ∂P) - ∫ ω, laplace D l (X a ω) w ∂P := by
  have hh : Measurable (exponent ξ γ α) :=
    ((Real.continuous_rpow_const ha).comp (((Real.continuous_rpow_const hg).comp
      (continuous_id.add (continuous_const (y := ξ)))).sub (continuous_const (y := ξ^γ)))).measurable
  have h1 := rate_action_measurable D l e hg ha hh
  have h2 : Measurable (fun z : State => (z,w)) := measurable_id.prodMk measurable_const
  have h3 := h1.comp h2
  change Measurable (fun z : State => action D l α e (exponent ξ γ α) z w) at h3
  have hi := field_bound (c := dualSize D w) (B := fun z => action D l α e (exponent ξ γ α) z w)
    h hm h3
    (fun z hz => rate_action_bound hl ha ha' hξ hg hg' he (C := exponent ξ γ α)
      (fun i hD => ⟨Real.rpow_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (hz i hD)) hg)) _,le_rfl⟩) hz hw)
  simp only [action_rate] at hi ⊢
  exact LocalExp.dynkin r hi h0 hab hb

theorem dual_dynkin (hl : 0 < l) (ha : 0 ≤ α) (ha' : α ≤ 2)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hε : 0 < ε) (hr : Represents κ ξ γ α)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (hx : ∀ i ∈ D, 0 ≤ x i)
    (h : Law P D T X) (hm : Moment P T X (dualSize D))
    (r : DualLocal P F D l α ε κ e x T X)
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ s in Ioc a b, ∫ ω, action D l α e (truncated κ ε) x (X s ω) ∂P) =
      (∫ ω, laplace D l x (X b ω) ∂P) - ∫ ω, laplace D l x (X a ω) ∂P := by
  have h1 := rate_action_measurable D l e hg ha (cut_measurable hε hr)
  have h2 : Measurable (fun z : State => (x,z)) := measurable_const.prodMk measurable_id
  have h3 := h1.comp h2
  change Measurable (fun z : State => action D l α e (truncated κ ε) x z) at h3
  have hi := field_bound (c := forwardSize D l ξ γ α x)
    (B := fun z => action D l α e (truncated κ ε) x z)
    h hm h3
    (fun z hz => (rate_action_bound hl ha ha' hξ hg hg' he (C := truncated κ ε)
      (fun i hi => trunc_le hr (hx i hi)) hx hz).trans_eq (mul_comm ..))
  simp only [action_rate] at hi ⊢
  exact LocalExp.dynkin r hi h0 hab hb

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.forward_dynkin
#print axioms Unified.Theory13.DC30.forward_dynkin
#check Unified.Theory13.DC30.dual_dynkin
#print axioms Unified.Theory13.DC30.dual_dynkin
