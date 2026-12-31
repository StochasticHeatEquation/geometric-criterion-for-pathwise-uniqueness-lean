import JointTransport.Extension

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Unified.JointTransport.Rigidity
open Theory06.Vague

variable {G : Measure ℝ → ℝ} {A B γ c : ℝ} {u v : ℝ → ℝ}

def identityAt (G : Measure ℝ → ℝ) (γ c : ℝ) (f u v : ℝ → ℝ) : Prop :=
  G (density (transform γ f u)) = c * G (density (transform γ f v))

/-- Passage to an arbitrary measurable nonnegative control is deterministic.
The chosen control may depend on the realized pair of densities. -/
theorem extend_controls (e : Extension G) (p : γ < 1)
    (a : atLevel u A) (b : atLevel v B) {C : Set (ℝ → ℝ)} (r : rich C)
    (h : ∀ f ∈ C, identityAt G γ c f u v)
    {f : ℝ → ℝ} (mf : AEMeasurable f volume) (pf : ∀ᵐ x ∂volume, 0 ≤ f x) :
    identityAt G γ c f u v := by
  obtain ⟨s,sc,lim⟩ := r.2 f mf pf
  have sm := fun n => r.1 (s n) (sc n)
  have l := e.transform_tendsto p a sm mf pf lim
  have k := (e.transform_tendsto p b sm mf pf lim).const_mul c
  exact tendsto_nhds_unique l (k.congr' (Eventually.of_forall fun n => (h _ (sc n)).symm))

theorem from_threshold (e : Extension G) (p : γ < 1)
    (a : atLevel u A) (b : atLevel v B)
    (h : ∀ f : ℝ → ℝ, AEMeasurable f volume → (∀ᵐ x ∂volume, 0 ≤ f x) →
      G (density (transform γ f u)) = 0 → G (density (transform γ f v)) = 0) :
    v ≤ᵐ[volume] u := by
  let d := 1-γ
  let f := fun x => (u x)^d / d
  have pd : 0 < d := sub_pos.mpr p
  have mf : AEMeasurable f volume :=
    (a.1.1.aestronglyMeasurable.aemeasurable.pow_const d).div_const d
  have pf : ∀ᵐ x ∂volume, 0 ≤ f x :=
    a.1.2.mono fun x px => div_nonneg (Real.rpow_nonneg px d) pd.le
  have cut (x : ℝ) : (1-γ)*f x = (u x)^d := by
    change d * ((u x)^d / d) = _
    field_simp
  have zero : G (density (transform γ f u)) = 0 := by
    apply (e.zero_iff (transform_level p a mf pf)).mpr
    refine ae_of_all _ fun x => ?_
    unfold transform absorb
    rw [cut]
    change (max (u x ^ d - u x ^ d) 0)^d⁻¹ = 0
    rw [sub_self,max_self,Real.zero_rpow (inv_pos.mpr pd).ne']
  have z := (e.zero_iff (transform_level p b mf pf)).mp (h f mf pf zero)
  filter_upwards [z,a.1.2] with x hx px
  by_contra! lt
  have q := Real.rpow_lt_rpow px lt pd
  have pp : 0 < max ((v x)^d - (u x)^d) 0 :=
    (sub_pos.mpr q).trans_le (le_max_left _ _)
  unfold transform absorb at hx
  rw [cut] at hx
  exact (Real.rpow_pos_of_pos pp d⁻¹).ne' hx

theorem diagonal_of_controls (e : Extension G) (p : γ < 1) (hc : 0 < c)
    (a : atLevel u A) (b : atLevel v B) {C : Set (ℝ → ℝ)} (r : rich C)
    (h : ∀ f ∈ C, identityAt G γ c f u v) : u =ᵐ[volume] v := by
  have eq := fun f mf pf => extend_controls e p a b r h (f:=f) mf pf
  have vu := from_threshold e p a b (fun f mf pf h0 => by
    have he := eq f mf pf
    unfold identityAt at he
    exact (mul_eq_zero.mp (he.symm.trans h0)).resolve_left hc.ne')
  have uv := from_threshold e p b a (fun f mf pf h0 => by
    have he := eq f mf pf
    unfold identityAt at he
    rw [he,h0,mul_zero])
  filter_upwards [uv,vu] with x le ge using le_antisymm le ge

/-- The probability space below is the fixed limit law. Only the full
event for an individual smooth control is provided by the input. -/
theorem rigid_absorbed_diagonal {E : Type*} [MeasurableSpace E] {Q : Measure E}
    (e : Extension G) (p : γ < 1) (hc : 0 < c)
    (g₁ g₂ : E → ℝ → ℝ) (y₁ y₂ : E → ℝ)
    (levels : ∀ᵐ z ∂Q, atLevel (g₁ z) (y₁ z) ∧ atLevel (g₂ z) (y₂ z))
    (ids : ∀ f, control f → ∀ᵐ z ∂Q, identityAt G γ c f (g₁ z) (g₂ z)) :
    ∀ᵐ z ∂Q, g₁ z =ᵐ[volume] g₂ z := by
  obtain ⟨C,ct,r⟩ := countable_controls
  have all : ∀ᵐ z ∂Q, ∀ f ∈ C, identityAt G γ c f (g₁ z) (g₂ z) :=
    (ae_ball_iff ct).mpr (fun f hf => ids f (r.1 f hf))
  filter_upwards [levels,all] with z hl h
  exact diagonal_of_controls e p hc hl.1 hl.2 r h

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.extend_controls
#print axioms Unified.JointTransport.Rigidity.extend_controls
#check @Unified.JointTransport.Rigidity.from_threshold
#print axioms Unified.JointTransport.Rigidity.from_threshold
#check @Unified.JointTransport.Rigidity.diagonal_of_controls
#print axioms Unified.JointTransport.Rigidity.diagonal_of_controls
#check @Unified.JointTransport.Rigidity.rigid_absorbed_diagonal
#print axioms Unified.JointTransport.Rigidity.rigid_absorbed_diagonal
