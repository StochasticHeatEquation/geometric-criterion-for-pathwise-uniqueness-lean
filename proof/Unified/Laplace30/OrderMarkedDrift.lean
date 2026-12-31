import Unified.Laplace30.OrderMarkedMean

/-! Apply the actual add-one sign on each time interval, integrate
the coordinate drift by Fubini and propagate by the killed semigroup. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Gap
open Theory11 (clock State Model Forever heat)
open Theory12 (sites semigroup gen gen_test zeroOutside)
open Theory12.DC30 (sliceClock massOp gapBalance gapFlux heat_occ coord_mean marked_flux_sign)
set_option maxHeartbeats 480000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {δ : Stable.Index}
    {N : Stable.MarkedPRM δ P F} {D : Finset ℤ} {M : Model D} {a b : State D}
    {X Y : Ω → Theory11.Path D} {R : Ω → ℝ} {C : ℝ}

theorem meanGap_slice (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    (hr : Measurable R) (hc : ∀ ω, ‖R ω‖ ≤ C)
    (i : D) (s t : ℝ≥0)
    (hsgn : (∫ ω, gapBalance M X Y i s t ω * R ω ∂P) ≤ 0) :
    Integrable (fun r => (gen D M.l *ᵥ meanGap P X Y R r) i) (sliceClock s t) ∧
    meanGap P X Y R t i - meanGap P X Y R s i ≤
      ∫ r in Ioc s t, (gen D M.l *ᵥ meanGap P X Y R r) i ∂clock := by
  let q (r : ℝ≥0) (ω : Ω) := gapFlux M X Y i ω r * R ω
  have hi : Integrable (Function.uncurry q) ((sliceClock s t).prod P) :=
    bounded_factor ((heat_occ (hb.trans hba) hx i s t).sub (heat_occ hb hy i s t))
      (hr.comp measurable_snd) (fun z => hc z.2)
  have he (r : ℝ≥0) : (gen D M.l *ᵥ meanGap P X Y R r) i = ∫ ω, q r ω ∂P :=
    (meanGap_drift hba hb hx hy hr hc r i).symm
  simp only [he]
  refine ⟨hi.integral_prod_left,?_⟩
  have ht := meanGap_int hba hb hx hy hr hc t i
  have hs := meanGap_int hba hb hx hy hr hc s i
  have hw : Integrable (fun ω => ∫ r in Ioc s t, q r ω ∂clock) P := hi.integral_prod_right
  rw [integral_integral_swap hi]
  apply sub_nonpos.mp
  refine le_trans (le_of_eq ?_) hsgn
  unfold meanGap
  rw [← integral_sub ht hs]
  have hdiff : Integrable (fun ω => (X ω t i - Y ω t i) * R ω -
      (X ω s i - Y ω s i) * R ω) P := ht.sub hs
  rw [← integral_sub hdiff hw]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [q,gapBalance,sub_mul,← integral_mul_const]

theorem meanGap_le {n : ℕ} (hn : 0 < n)
    {M : Model (sites n)} (hl : M.l = 1/(n:ℝ)) {a b : State (sites n)}
    {X Y : Ω → Theory11.Path (sites n)} (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    (t v : ℝ≥0) {ψ : State (sites n) → ℝ}
    (hψ : Measurable ψ) (hd : Antitone ψ) (hp : ∀ x, 0 ≤ ψ x) (hc : ∀ x, ‖ψ x‖ ≤ C)
    (i : sites n) :
    (∫ ω, (X ω t i - Y ω t i) * ψ (Y ω v) ∂P) ≤
      ((semigroup n t *ᵥ a) i - (semigroup n t *ᵥ b) i) * ∫ ω, ψ (Y ω v) ∂P := by
  let R := fun ω => ψ (Y ω v)
  have hr : Measurable R := hψ.comp (((hy v).adapted v).mono (F.le v) le_rfl)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  have hc' : ∀ ω, ‖R ω‖ ≤ C := fun ω => hc (Y ω v)
  have ha : 0 ≤ ∑ j, a j := Finset.sum_nonneg (fun j _ => (hb.trans hba) j)
  have hbnd := meanGap_bdd hba hb hx hy hr hc' hC
  have h := compare hn (meanGap P X Y R)
    (fun _ => ⟨_,mul_nonneg ha hC,fun s _ => hbnd s⟩) (by
      intro j s u hsu
      have h := meanGap_slice hba hb hx hy hr hc' j s u
        (marked_flux_sign hba hb hx hy j hsu v hψ hd hp hc).2
      rw [hl] at h
      exact h) t i
  rw [meanGap_zero hx hy R,Matrix.mulVec_smul,Matrix.mulVec_sub,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,mul_comm] at h
  exact h

end Unified.Laplace30.DualOrder.Gap
