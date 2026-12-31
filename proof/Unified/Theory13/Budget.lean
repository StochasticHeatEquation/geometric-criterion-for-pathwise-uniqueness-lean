import Unified.Theory13.Horizon

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory13

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {κ : Measure ℝ} {ε : ℝ}
  {D : Finset ℤ} {l α : ℝ} {e f : ℤ → ℝ} {N : ℤ → Ω → Measure Point}

/-- The entire sum of accepted mass at one site, including a possible
overshoot, is bounded in L¹ using the first mark moment alone. -/
theorem site_budget (hl : 0 < l) (ha : 1 < α) (hε : 0 < ε)
    (hf : ∀ i ∈ D, 0 ≤ f i) (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (C : Stops P F T D l α ε κ e f N) (n : ℕ) {i : ℤ} (hi : i ∈ D)
    (he : e i = 0 ∨ e i = 1)
    (hN : HasCompensator P F (clock T) (κ.restrict (Ici ε)) (N i)) :
    let q := rate l α e (live (C.τ n) (C.u n)) i
    (∀ᵐ ω ∂P, raw (N i) (accepted q) ω < ∞) ∧
    Integrable (fun ω => (raw (N i) (accepted q) ω).toReal) P ∧
    (∫ ω, (raw (N i) (accepted q) ω).toReal ∂P) ≤
      (T : ℝ) * (∫ z in Ici ε, z ∂κ) * l * (C.R n / l) ^ α := by
  let q := rate l α e (live (C.τ n) (C.u n)) i
  let b := ∫ z in Ici ε, z ∂κ
  let B := l * (C.R n / l) ^ α
  have hz : ∀ᵐ z ∂κ.restrict (Ici ε), 0 ≤ z :=
    (ae_restrict_mem measurableSet_Ici).mono fun _ h => hε.le.trans h
  have hb : 0 ≤ b := integral_nonneg_of_ae hz
  have hR := le_trans (mul_nonneg hl.le (Finset.sum_nonneg hf)) (C.above n).le
  have hq : Measurable[F.predictable] q := by
    have hw : Measurable[F.predictable] (fun p => live (C.τ n) (C.u n) p i) := by
      simp only [live, ite_apply, Pi.zero_apply]
      exact stopped_left (x := fun p => C.x n p i) (u := fun p => C.u n p i)
        (C.stop n) (fun s => C.adapted n s i hi) (fun ω s hs hτ => C.left n ω s hs hτ i hi)
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const.mul (hw.pow_const α)
  have hbound (p) : 0 ≤ q p ∧ q p ≤ B := by
    obtain ⟨hp,hs⟩ := before_bound hR (C.before n) (C.left n) p
    exact threshold hl ha hp hs hi he
  obtain ⟨hfin,hj,hA,hmean⟩ := compensate (b := b) hN hk hz rfl hq hbound
  refine ⟨hfin,hj,hmean.trans_le ?_⟩
  have hclock : (clock T).real univ = T := by
    rw [measureReal_def, clock, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.toReal_ofReal (NNReal.coe_nonneg T)
  calc
    _ ≤ ∫ _ω, (∫ _s, b * B ∂clock T) ∂P := by
      refine integral_mono hA (integrable_const _) fun ω => ?_
      unfold loss
      exact integral_mono_of_nonneg (ae_of_all _ fun s => mul_nonneg hb (hbound (s,ω)).1)
        (integrable_const _) (ae_of_all _ fun s =>
          mul_le_mul_of_nonneg_left (hbound (s,ω)).2 hb)
    _ = _ := by
      rw [integral_const, integral_const, hclock, probReal_univ, one_smul, smul_eq_mul]
      unfold B b
      ring

#print axioms site_budget
end Unified.Theory13
