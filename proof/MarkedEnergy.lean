import MarkedRows

/-! Damped stability on the original law. The rows below include the removed
large-mark compensator. Boundary errors are evaluated only at the fixed field.
No uniform L² bound or convergence of either field sequence is assumed. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}

def loc (z : ℝ × Ω × ℝ) : ℝ := z.2.2

theorem loc_meas : Measurable (loc (Ω := Ω)) := measurable_snd.snd

theorem loc_boundary (P : Measure Ω) [IsProbabilityMeasure P] (ha : Convex ℝ A) :
    ∀ᵐ z ∂planeNoise P, loc z ∉ frontier A := by
  have hb : ∀ᵐ x : ℝ ∂volume, x ∉ frontier A := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using ha.addHaar_frontier volume
  have hc : ∀ᵐ z ∂P.prod (volume : Measure ℝ), z.2 ∉ frontier A :=
    Measure.quasiMeasurePreserving_snd.ae hb
  exact Measure.quasiMeasurePreserving_snd.ae hc

omit m in
theorem emit_confined (A : Set ℝ) (ξ γ : ℝ) (q : ℝ × Ω × ℝ → ℝ)
    (hx : confined T X) : confined T (emit A ξ γ q X) := by
  intro z hz
  simp [emit,hx z hz,Couple.shifted,Set.indicator]

theorem emit_meas (ha : Convex ℝ A) (ξ γ : ℝ) {q : ℝ × Ω × ℝ → ℝ}
    (hq : Measurable q) (mx : Measurable X) : Measurable (emit A ξ γ q X) :=
  (Couple.shifted_measurable ha.ordConnected.measurableSet ξ γ).comp (hq.prodMk mx)

def misfit (P : Measure Ω) (A : Set ℝ) (ξ γ : ℝ) (Y : ℝ × Ω × ℝ → ℝ) (n : ℕ) :=
  ∫ z, (emit A ξ γ (midpoint (n+2) ∘ loc) Y z - emit A ξ γ loc Y z)^2 ∂planeNoise P

def lip2 (ξ γ : ℝ) := 2 * (1 + (γ * ξ ^ (γ-1))^2)

theorem misfit_nn (P : Measure Ω) (A : Set ℝ) (ξ γ : ℝ) (Y : ℝ × Ω × ℝ → ℝ) (n : ℕ) :
    0 ≤ misfit P A ξ γ Y n := integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure P] in
theorem emit_control (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (ha : Convex ℝ A)
    (hη : 0 ≤ η) (hx : confined T X) (hy : confined T Y)
    (ix : MemLp X 2 (planeNoise P)) (iy : MemLp Y 2 (planeNoise P)) (n : ℕ) :
    energy P η (emit A ξ γ (midpoint (n+2) ∘ loc) X - emit A ξ γ loc Y) ≤
      lip2 ξ γ * (energy P η (X-Y) + misfit P A ξ γ Y n) := by
  let q : ℝ × Ω × ℝ → ℝ := midpoint (n+2) ∘ loc
  let L := γ * ξ ^ (γ-1)
  have hq : Measurable q := (midpoint_meas _).comp loc_meas
  have hm := ha.ordConnected.measurableSet
  have hc := weighted_mem ((emit_L2 hξ hg hg' hm hq ix).sub (emit_L2 hξ hg hg' hm loc_meas iy))
    (confines_sub (emit_confined _ _ _ _ hx) (emit_confined _ _ _ _ hy)) hη
  have hd := weighted_mem (ix.sub iy) (confines_sub hx hy) hη
  have hj := ((emit_L2 hξ hg hg' hm hq iy).sub (emit_L2 hξ hg hg' hm loc_meas iy)).integrable_sq
  unfold energy misfit
  erw [← integral_add hd hj, ← integral_const_mul]
  refine integral_mono hc ((hd.add hj).const_mul _) ?_
  intro z
  let s := emit A ξ γ q X z
  let t := emit A ξ γ q Y z
  let b := emit A ξ γ loc Y z
  change weight η z.1 * (s-b)^2 ≤ 2*(1+L^2)*(weight η z.1 * (X z-Y z)^2 + (t-b)^2)
  have h₀ := (weight_pos η z.1).le
  have h₁ : |s-t| ≤ L * |X z-Y z| :=
    Couple.shifted_lipschitz A (q z) hξ hg hg' (Y z) (X z)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs,mul_pow,sq_abs] at h₂
  have h₃ : (s-b)^2 ≤ 2*(L^2*(X z-Y z)^2 + (t-b)^2) := by
    nlinarith only [h₂,sq_nonneg (s-t-(t-b))]
  have h₄ : weight η z.1 * (t-b)^2 ≤ (t-b)^2 := by
    by_cases hz : z.1 ∈ Set.Ioo 0 T
    · exact mul_le_of_le_one_left (sq_nonneg _) (weight_le hη hz.1.le)
    have he : t = 0 := emit_confined _ _ _ _ hy z hz
    have hf : b = 0 := emit_confined _ _ _ _ hy z hz
    simp [he,hf]
  linarith only [mul_le_mul_of_nonneg_left h₃ h₀, h₄,
    mul_nonneg h₀ (sq_nonneg (X z-Y z)), mul_nonneg (sq_nonneg L) (sq_nonneg (t-b))]

variable {Z : ℕ → ℝ × Ω × ℝ → ℝ}

set_option maxHeartbeats 700000 in
theorem marked_field_limit (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ha : Convex ℝ A) (hy : confined T Y) (hz : ∀ n, confined T (Z n))
    (my : Measurable Y) (mz : ∀ n, Measurable (Z n))
    (iy : MemLp Y 2 (planeNoise P)) (iz : ∀ n, MemLp (Z n) 2 (planeNoise P))
    (h₁ : ∀ n, GridRow D S hK μ (n+2) T (Z n)
      (emit A ξ γ (midpoint (n+2) ∘ loc) (Z n)))
    (h₂ : FreeRow D S hK μ T Y (emit A ξ γ loc Y)) :
    Tendsto (fun n => ∫ z, (Z n z - Y z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  let B := emit A ξ γ loc Y
  let G := fun n => emit A ξ γ (midpoint (n+2) ∘ loc) (Z n)
  let M := multiplier a K S
  let δ := misfit P A ξ γ Y
  have hM := (multiplier_pos a K S).le
  have hδ (n : ℕ) : 0 ≤ δ n := misfit_nn .. 
  have hq (n : ℕ) : Measurable (midpoint (n+2) ∘ loc (Ω := Ω)) :=
    (midpoint_meas _).comp loc_meas
  have hb : confined T B := emit_confined _ _ _ _ hy
  have hgg (n : ℕ) : confined T (G n) := emit_confined _ _ _ _ (hz n)
  have mb : Measurable B := emit_meas ha _ _ loc_meas my
  have mg (n : ℕ) : Measurable (G n) := emit_meas ha _ _ (hq n) (mz n)
  have ib : MemLp B 2 (planeNoise P) :=
    emit_L2 hξ hg hg' ha.ordConnected.measurableSet loc_meas iy
  have ig (n : ℕ) : MemLp (G n) 2 (planeNoise P) :=
    emit_L2 hξ hg hg' ha.ordConnected.measurableSet (hq n) (iz n)
  have hdl : Tendsto δ atTop (𝓝 0) :=
    (emit_fixed hξ hg hg' ha.ordConnected.measurableSet loc_meas
      (loc_boundary P ha) iy).comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun n => energy P 0 (Z n - Y) + δ n) atTop (𝓝 0) := by
    refine mild_stability_succ (μ := planeNoise P) (b := fun n => G n - B)
      (C := 4*M) (L := lip2 ξ γ) (E := fun n η => energy P η (Z n - Y) + δ n)
      (R := fun n _ => M * (∫ p, fixedCost P μ T B (n+2) p) + δ n)
      hT (mul_nonneg (by norm_num) hM) measurable_fst measurable_snd.snd
      (fun n => (mg n).sub mb) (fun n _ h =>
        weighted_mem ((ig n).sub ib) (confines_sub (hgg n) hb) h)
      (fun n _ _ => add_nonneg (energy_nn ..) (hδ n)) ?_ ?_ ?_ ?_
    · intro n η hη
      rw [mul_add]
      exact add_le_add (energy_lower ((iz n).sub iy) (confines_sub (hz n) hy) hη)
        (mul_le_of_le_one_left (hδ n) (weight_le hη hT.le))
    · intro η _
      simpa only [Function.comp_def,mul_zero,zero_add] using
        ((((fixedCost_limit μ hT mb ib).comp (tendsto_add_atTop_nat 2)).const_mul M).add hdl)
    · intro n η hη
      exact emit_control hξ hg hg' ha hη (hz n) hy (iz n) iy n
    · intro n η hη
      rw [add_right_comm (M * _) (δ n)]
      exact add_le_add (stable_weight (Nat.succ_pos (n+1)) hT hη (hz n) hy hb (hgg n)
        mb (mg n) ib (ig n) (iz n) iy (h₁ n) h₂) le_rfl
  have h := hlim.sub hdl
  simpa only [add_sub_cancel_right,sub_zero,energy,weight,zero_mul,neg_zero,
    Real.exp_zero,one_mul,Pi.sub_apply] using h


end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.loc_boundary
#print axioms Unified.Theory12.DC30.loc_boundary
#check Unified.Theory12.DC30.emit_control
#print axioms Unified.Theory12.DC30.emit_control
#check Unified.Theory12.DC30.marked_field_limit
#print axioms Unified.Theory12.DC30.marked_field_limit
