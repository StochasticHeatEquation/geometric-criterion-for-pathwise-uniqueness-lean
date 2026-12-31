import Unified.R7.GridEndpoint

noncomputable section
namespace L29Grid.OldAngleSemantic
open Real MeasureTheory Theory05 Theory05.Universal SHEUnified.Group24
open Theory05.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-- Exact original angular samples, with arbitrary sound interval enclosures.
Their values need not equal the later L29Grid.rawRows implementation. The
integer result and scalar check still consume the SAME provided samples. -/
structure Witness (k : L29Grid.Key) (x : Table.Angle) (eps : ℚ) where
  head : Sample
  tail : List Sample
  f : ℕ → ℕ
  w : -1 < (k.w : ℝ)
  l : 0 < k.bare.lam
  b : 0 ≤ k.bare.b
  b' : k.bare.b < 1
  epsilon : 0 ≤ (eps : ℝ)
  guard : L29Grid.active k x.j →
    D k.bare / (4*112^2*(1-k.bare.b)) ≤ (eps : ℝ)
  inputs : ∀ a ∈ head::tail, Inputs
    (general_used x.j (L29Grid.param k x.j)) (general_hAt x.j) (k.w : ℝ) a
  mesh_ok : mesh head tail
  origin : head.t = 0
  cutoff : Cutoff (L29Grid.param k x.j) (tail.getLastD head).t
  powers_ok : 0 < x.j → ∀ i ≤ 8192, meets x.j i (f i)
  operand_ok : Table.result x (general_radius x.j (L29Grid.param k x.j))
    ((head::tail).map Sample.q) f
  scalar_ok : Table.Scalar x

/-- The exact old fixed scalar check uses the same literal phi; no
comparison of old and new directed-rounded pi implementations. -/
theorem cert_grid_from_old_samples {k : L29Grid.Key} {x : Table.Angle}
    {eps : ℚ} (h : Witness k x eps) :
    0 < L29Grid.N x ∧ 0 ≤ (eps : ℝ) ∧
    (x.j = 0 → ∀ θ t, max 0 (L29Grid.test k x.j θ t) ≤ L29Grid.N x) ∧
    (0 < x.j → k.bare.b = 0 → L29Grid.Lq k x.j 0 (L29Grid.N x)) ∧
    (L29Grid.active k x.j →
      D k.bare/(4*112^2*(1-k.bare.b)) ≤ (eps : ℝ) ∧
      ∀ s : ℤ, -112 ≤ s → s ≤ 112 →
      L29Grid.Lq k x.j (L29Grid.shift k s) (L29Grid.N x)) := by
  have hn : 0 < L29Grid.N x := div_pos (by exact_mod_cast h.scalar_ok.2.1)
    (by exact_mod_cast h.scalar_ok.2.2.1)
  have ho := Table.operand_real h.operand_ok
  have hs := Table.scalar_real h.scalar_ok
  have H := general_entry x.j (L29Grid.param k x.j) h.w h.inputs h.mesh_ok h.origin h.cutoff
    _ h.f h.powers_ok hn Unified.Theory07.phiZero_pos.le fixed_phi ho hs
  refine ⟨hn,h.epsilon,?_,?_,?_⟩
  · intro hj
    rw [ite_eq_left hj] at H
    intro θ t
    unfold L29Grid.test
    rw [←factor_eq h.w]
    exact H θ t
  · intro hj hb
    rw [ite_eq_right hj.ne'] at H
    have H0 := H 0 (by omega)
    have heq : target (L29Grid.param k x.j) (general_hAt x.j) (k.w : ℝ) 0 =
        fun t => L29Grid.test k x.j 0 t := by
      funext t
      unfold target L29Grid.test
      rw [factor_eq h.w]
      simp [L29Grid.param, F]
    rw [heq] at H0
    simp only [normValue,general_exponent_eq x.j hj] at H0
    exact H0
  · intro ha
    refine ⟨h.guard ha,?_⟩
    intro s hs hs'
    rw [ite_eq_right ha.2.ne'] at H
    have hr : general_radius x.j (L29Grid.param k x.j) = 112 := by
      unfold general_radius
      exact ite_eq_left (show 0 < (L29Grid.param k x.j).b ∧ 0 < x.j from ha)
    have Hs := H s (by rw [hr]; omega)
    have heq : target (L29Grid.param k x.j) (general_hAt x.j) (k.w : ℝ) s =
        fun t => L29Grid.test k x.j (L29Grid.shift k s) t := by
      funext t
      unfold target L29Grid.test
      rw [factor_eq h.w]
      change F (L29Grid.param k x.j) ((s:ℝ)*general_gridStep x.j (L29Grid.param k x.j)) t _ _ = _
      rw [L29Grid.shift_eq k x.j ha h.l s]
      rfl
    rw [heq] at Hs
    simp only [normValue,general_exponent_eq x.j ha.2] at Hs
    exact Hs

/-- Literal endpoint used by the angular support-row proof, with the same
physical parameters, N and epsilon; no new hypothesis on later grid code. -/
theorem endpoint_of_old_samples {k : L29Grid.Key} {x : Table.Angle}
    {eps : ℚ} (h : Witness k x eps) :
    R7Shift.Endpoint k.a k.B k.l k.b k.w (L29Grid.index x.j) (L29Grid.N x) eps := by
  obtain ⟨hn,he,h0,h1,h2⟩ := cert_grid_from_old_samples h
  refine ⟨hn,he,?_,?_⟩
  · intro hb
    have hb' : 0 < (k.b:ℝ) := pos_of_mul_pos_left hb (by unfold L29Grid.index; positivity)
    have hj : 0 < x.j := Nat.pos_of_ne_zero (fun hj => by simp [L29Grid.index,hj] at hb)
    exact (h2 ⟨hb',hj⟩).1
  intro θ hθ
  by_cases hj : x.j = 0
  · rw [R7Shift.NormBound,ite_eq_left (by simp [L29Grid.index,hj])]
    exact Filter.Eventually.of_forall fun t => by
      simpa only [L29Grid.test_eq,max_comm (0:ℝ)] using h0 hj θ t
  have hp : 0 < x.j := Nat.pos_of_ne_zero hj
  have hip : 0 < L29Grid.index x.j := by unfold L29Grid.index; positivity
  unfold R7Shift.admissible at hθ
  apply L29Grid.lp hp
  by_cases hb : (k.b:ℝ) = 0
  · rw [ite_eq_left hb] at hθ
    exact hθ.symm ▸ h1 hp hb
  rw [ite_eq_right hb,ite_eq_right hip.ne'] at hθ
  obtain ⟨i,hi,hj',rfl⟩ := hθ
  have hs : (i:ℝ)*R7Shift.step k.a k.B k.l k.b = L29Grid.shift k i := by
    unfold R7Shift.step R7Shift.rad L29Grid.shift
    rw [←mul_div_assoc]
    rfl
  rw [hs]
  exact (h2 ⟨lt_of_le_of_ne h.b (Ne.symm hb),hp⟩).2 i hi hj'

#print axioms cert_grid_from_old_samples
#print axioms endpoint_of_old_samples
end L29Grid.OldAngleSemantic
