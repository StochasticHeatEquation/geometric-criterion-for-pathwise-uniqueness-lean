import FullSlab
import WalshBridge

/-! On the original noise, produce the actual V and its Hilbert integral.
One V works for every sub-sigma-field of F 0. The stable branch uses
Local20.jump_construct_positive. Gaussian positivity is reduced to
deterministic nonnegative starts with compactly cut multipliers. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

def signedStart (σ : Ω → SignedMeasure ℝ) :=
  start (posStart ∘ σ) - start (negStart ∘ σ)

def Estimates (P : Measure Ω) (F : Filtration ℝ≥0 m) (σ : Ω → SignedMeasure ℝ)
    (U V R : Ω → Field) (α C : ℝ) : Prop :=
  (∀ᵐ z ∂slab, Integrable (fun ω => V ω z) P ∧
    ∀ᵐ ω ∂P, P[fun w => |V w z| | F 0] ω ≤ variationHeat σ ω z) ∧
  ∀ G : MeasurableSpace Ω, G ≤ F 0 →
    ∀ᵐ ω ∂P, P[normAt 2 (U-V) | G] ω ≤ C * P[normAt α R | G] ω

theorem heat_sum (σ : Ω → SignedMeasure ℝ) :
    variationHeat σ = initialField (posStart ∘ σ) + initialField (negStart ∘ σ) := by
  funext ω z
  exact (jordan_heat (σ ω) z.1 z.2).symm

theorem stable_local {D : Stable.MarkedPRM a P F}
    (ht : Measurable[F 0] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P a.val R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M) :
    ∃ V Z, Tail.Pred F (readField V) ∧ FiniteWeighted P 2 V ∧
      Tail.Jump e D (driver (linearInput b V)) 0 1 univ Z ∧
      Mild P (signedStart σ) Z V ∧ Estimates P F σ U V R a.val (errorCost (stableCost a)) := by
  obtain ⟨hξ,hη⟩ := jordan_meas ht he
  obtain ⟨iξ,iη⟩ := jordan_mass hi (fun A hA => (he A hA).mono (F.le 0) le_rfl)
  obtain ⟨X,N,px,ix,k,hx,hX⟩ := jump_construct_positive e D hξ iξ hb pb
  obtain ⟨Y,L,py,iy,l,hy,hY⟩ := jump_construct_positive e D hη iη hb pb
  have hB := (threshold_pos a.val (stableCost a)).le
  have h1 := full_jump_mean hξ iξ hB hb pb ix px hx k
  have h2 := full_jump_mean hη iη hB hb pb iy py hy l
  have hd := full_signed_domination px py ix iy hX hY h1 h2
  have iv := finite_sub_pred px py ix iy
  have pv := pred_sub px py
  have q := linear_pred pb pv
  have hf := linear_clock_finite a.property.1 a.property.2.le hB hb iv
  obtain ⟨Z,hZ⟩ := Tail.jump_exists e D (driver_pred q) MeasurableSet.univ hf
  have hv : Mild P (signedStart σ) Z (X-Y) := by
    refine difference_mild hx hy (terminal_sub e fun i => ?_)
    refine Couple.jump_before (t := 1) (never F) (driver_pred (linear_pred pb px))
      (driver_pred (linear_pred pb py)) (driver_pred q)
      (linear_clock_finite a.property.1 a.property.2.le hB hb ix)
      (linear_clock_finite a.property.1 a.property.2.le hB hb iy) hf k l hZ (e i) ?_ ?_
    · rw [input_sub]
      exact driver_sub _ _ _
    · intro s ω z hs
      simp [driver_late _ ω z hs]
  refine ⟨X-Y,Z,pv,iv,hZ,hv,?_,fun G hG =>
    jump_comparison (m := m) (G := G) hG hb hu hv iu iv ir pr q j hZ⟩
  rw [heat_sum]
  filter_upwards [full_integrable_sections iv pv, hd] with z hi' hd' using ⟨hi', hd'⟩

variable {W : WhiteNoise P F}

theorem deterministic_of_compact
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b))
    (hc : ∀ n, DeterministicSign W e (cut n b)) : DeterministicSign W e b := by
  intro μ X M px ix j hx
  obtain ⟨p, f, hj⟩ := j
  have hs : Measurable[F 0] (start (fun _ : Ω => μ)) := start_meas measurable_const
  have his : Integrable (start (fun _ : Ω => μ)) P :=
    start_int measurable_const (integrable_const _)
  choose Y L py iy hy uy using fun n =>
    construct_white e W hs his (cut_coeff n (threshold_pos _ _).le hb).1 (cut_pred n pb)
  refine (walsh_remove_cut hb pb px py ix iy hx uy hj ?_).2
    (fun n => hc n μ (Y n) (L n) (py n) (iy n) (hy n) (uy n))
  intro n
  obtain ⟨_, _, h⟩ := hy n
  exact h

theorem white_local
    (ht : Measurable[F 0] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) (hc : ∀ n, DeterministicSign W e (cut n b))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P 2 R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    ∃ (V : Ω → Field) (Z : ℝ≥0 → Ω → Hilbert) (pv : Tail.Pred F (readField V))
      (iv : FiniteWeighted P 2 V),
      Tail.Walsh W e (driver_pred (linear_pred pb pv))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) Z ∧
      Mild P (signedStart σ) Z V ∧
      Estimates P F σ U V R 2 (errorCost (Tail.gaussConst 1)) := by
  obtain ⟨hξ,hη⟩ := jordan_meas ht he
  obtain ⟨iξ,iη⟩ := jordan_mass hi (fun A hA => (he A hA).mono (F.le 0) le_rfl)
  have sgn := deterministic_of_compact hb pb hc
  obtain ⟨X,N,px,ix,k,hx⟩ := construct_white e W (start_meas hξ)
    (start_int (hξ.mono (F.le 0) le_rfl) iξ) hb pb
  obtain ⟨Y,L,py,iy,l,hy⟩ := construct_white e W (start_meas hη)
    (start_int (hη.mono (F.le 0) le_rfl) iη) hb pb
  have hX := random_positive hξ iξ hb pb sgn px ix k hx
  have hY := random_positive hη iη hb pb sgn py iy l hy
  obtain ⟨_, _, hk⟩ := k
  obtain ⟨_, _, hl⟩ := l
  have h1 := full_walsh_mean hξ iξ hb pb ix px hx hk
  have h2 := full_walsh_mean hη iη hb pb iy py hy hl
  have hd := full_signed_domination px py ix iy hX hY h1 h2
  have iv := finite_sub_pred px py ix iy
  have pv := pred_sub px py
  have q := linear_pred pb pv
  have hf := linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv
  obtain ⟨Z,hZ⟩ := Tail.walsh_exists e W (driver_pred q) hf
  have hv : Mild P (signedStart σ) Z (X-Y) := by
    refine difference_mild hx hy (terminal_sub e fun i => ?_)
    refine Couple.white_before (t := 1) (never F) hk hl hZ (e i) ?_ ?_
    · rw [input_sub]
      exact driver_sub _ _ _
    · intro s ω z hs
      simp [driver_late _ ω z hs]
  refine ⟨X-Y,Z,pv,iv,hZ,hv,?_,fun G hG =>
    walsh_comparison (m := m) (G := G) hG hb hu hv iu iv ir pr q j hZ⟩
  rw [heat_sum]
  filter_upwards [full_integrable_sections iv pv, hd] with z hi' hd' using ⟨hi', hd'⟩

end Unified.Local20.DC30
end

#check Unified.Local20.DC30.heat_sum
#print axioms Unified.Local20.DC30.heat_sum
#check Unified.Local20.DC30.stable_local
#print axioms Unified.Local20.DC30.stable_local
#check Unified.Local20.DC30.deterministic_of_compact
#print axioms Unified.Local20.DC30.deterministic_of_compact
#check Unified.Local20.DC30.white_local
#print axioms Unified.Local20.DC30.white_local
