import Unified.Local20.WindowGeometry

/-! The signed Walsh comparison uses one prescribed white noise for the signed
equation and both Jordan evolutions. The only linear existence input is for
nonnegative initial measures. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
set_option maxHeartbeats 1200000

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {X Y U V H R b : Ω → Field} {S : Ω → Hilbert} {M N L : ℝ≥0 → Ω → Hilbert}
    {ξ η : Ω → FiniteMeasure ℝ}
variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

abbrev whiteThreshold := threshold 2 (Tail.gaussConst 1)

def WhitePositive (W : WhiteNoise P F) (e : HilbertBasis ι ℝ Hilbert) : Prop :=
  ∀ {b : Ω → Field} {ξ : Ω → FiniteMeasure ℝ},
    Measurable[F 0] ξ → Integrable (fun ω => ((ξ ω).mass : ℝ)) P →
    ∀ (hb : Coefficient P whiteThreshold b) (pb : Tail.Pred F (readField b)),
    ∃ (X : Ω → Field) (N : ℝ≥0 → Ω → Hilbert)
      (px : Tail.Pred F (readField X)) (ix : FiniteWeighted P 2 X),
      Mild P (start ξ) N X ∧
      Tail.Walsh W e (driver_pred (linear_pred pb px))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb ix) N ∧ Positive P X

theorem walsh_witness (pos : WhitePositive W e) (hG : G ≤ F 0)
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hη : Measurable[F 0] η) (iη : Integrable (fun ω => ((η ω).mass : ℝ)) P)
    (hb : Coefficient P whiteThreshold b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (ir : FiniteWeighted P 2 R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start ξ - start η) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    witness G (F 0) P U (initialField ξ + initialField η)
      (residualClock 2 R) 2 (errorCost (Tail.gaussConst 1)) := by
  obtain ⟨X,N,px,ix,hx,k,hX⟩ := pos hξ iξ hb pb
  obtain ⟨Y,L,py,iy,hy,l,hY⟩ := pos hη iη hb pb
  have h1 := walsh_field_mean hξ iξ hb pb ix px hx k
  have h2 := walsh_field_mean hη iη hb pb iy py hy l
  have hd := signed_domination px py ix iy hX hY h1 h2
  have iv := finite_sub_pred px py ix iy
  have pv := pred_sub px py
  have q := linear_pred pb pv
  have hf := linear_clock_finite (by norm_num : (1:ℝ) < 2) le_rfl (threshold_pos _ _).le hb iv
  obtain ⟨Z,hZ⟩ := Tail.walsh_exists e W (driver_pred q) hf
  have hv : Mild P (start ξ - start η) Z (X-Y) := by
    refine difference_mild hx hy (terminal_sub e fun i => ?_)
    refine Couple.white_before (t := 1) (never F) k l hZ (e i) ?_ ?_
    · rw [input_sub]
      exact driver_sub _ _ _
    · intro s ω z hs
      simp [driver_late _ ω z hs]
  exact witness_of_comparison (by norm_num : (0:ℝ) < 2) pu pv iu iv ir
    ((initial_field_int (hξ.mono (F.le 0) le_rfl) iξ).add
      (initial_field_int (hη.mono (F.le 0) le_rfl) iη)) hd
    (walsh_comparison hG hb hu hv iu iv ir pr q j hZ)

theorem walsh_signed_witness {σ : Ω → SignedMeasure ℝ}
    (pos : WhitePositive W e) (hG : G ≤ F 0)
    (ht : Measurable[F 0] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P whiteThreshold b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (ir : FiniteWeighted P 2 R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start (posStart ∘ σ) - start (negStart ∘ σ)) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    witness G (F 0) P U (variationHeat σ)
      (residualClock 2 R) 2 (errorCost (Tail.gaussConst 1)) := by
  obtain ⟨hξ,hη⟩ := jordan_meas ht he
  obtain ⟨iξ,iη⟩ := jordan_mass hi (fun A hA => (he A hA).mono (F.le 0) le_rfl)
  have h : variationHeat σ = initialField (posStart ∘ σ) + initialField (negStart ∘ σ) := by
    funext ω p
    exact (jordan_heat (σ ω) p.1 p.2).symm
  rw [h]
  exact walsh_witness pos hG hξ iξ hη iη hb pb pu iu ir pr hu j

end Unified.Local20

#check @Unified.Local20.WhitePositive
#check @Unified.Local20.walsh_witness
#print axioms Unified.Local20.walsh_witness
#check @Unified.Local20.walsh_signed_witness
#print axioms Unified.Local20.walsh_signed_witness
