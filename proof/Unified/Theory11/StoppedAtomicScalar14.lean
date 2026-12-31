import Unified.MildRestart
import Unified.MildStableRisk
import Unified.TailStableRisk
import Unified.Theory11.Maximal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable
open scoped NNReal ENNReal Topology
namespace SHEG14.StoppedSquare
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- Cutting the actual compensated integral, including the crossing jump. -/
theorem before_stop (hi : Compensated D g I) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Compensated D (g - (later τ).indicator g) (fun t ω => I (min (τ ω) t) ω) := by
  have he : I - (fun t ω => I t ω - I (min (τ ω) t) ω) =
      (fun t ω => I (min (τ ω) t) ω) := by
    funext t ω
    simp [Pi.sub_apply]
  rw [← he]
  exact hi.sub (hi.after_stop hτ)

def globalLocalization (hf : MemLp g 2 (P.prod (intensity a))) :
    Localization a P F g where
  seq := fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0)
  stop := fun n => isStoppingTime_const F (n : ℝ≥0)
  square := fun n => stopped_memLp (isStoppingTime_const F (n : ℝ≥0)) hf
  cover := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ae_of_all P (fun _ => ⟨n, WithTop.coe_le_coe.mpr hn.le⟩)

/-- The original locally compensated version agrees with the isometric process
when its masked, stopped integrand has finite expected square clock. -/
theorem square_process (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hf : MemLp g 2 (P.prod (intensity a))) (t : ℝ≥0) :
    I t =ᵐ[P] D.process hp hf t := by
  exact (hi.localized_eq hp (globalLocalization hf) t).trans
    (D.localized_of_square hp (globalLocalization hf) hf t)

theorem mask_pred (hp : MarkedPredictable F g) {r : ℝ≥0} {G : Set Ω}
    (hG : MeasurableSet[F r] G) (hz : ∀ z, z.2.1 ≤ r → g z = 0) :
    MarkedPredictable F ((G ×ˢ (univ : Set Point)).indicator g) := by
  have he : (G ×ˢ univ).indicator g = (futureSet r G).indicator g := by
    ext z
    by_cases ht : z.2.1 ≤ r
    · simp [indicator,hz z ht]
    · by_cases hw : z.1 ∈ G <;> simp [futureSet,not_le.mp ht,hw]
  rw [he]
  exact hp.futureSet hG

theorem mask_square (hf : MemLp g 2 (P.prod (intensity a))) {r : ℝ≥0} {G : Set Ω}
    (hG : MeasurableSet[F r] G) :
    MemLp ((G ×ˢ (univ : Set Point)).indicator g) 2 (P.prod (intensity a)) :=
  hf.indicator ((F.le r _ hG).prod MeasurableSet.univ).nullMeasurableSet

/-- Terminal equality with the actual square-integrable compensated sum. -/
theorem square_terminal (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hf : MemLp g 2 (P.prod (intensity a))) (T : ℝ≥0)
    (hs : ∀ z, z.2.1 = 0 ∨ T < z.2.1 → g z = 0) :
    I T =ᵐ[P] (D.predictableIntegral hp hf : Ω → ℝ) := by
  let hT := isStoppingTime_const F T
  have he : stopped (fun _ => (T : WithTop ℝ≥0)) g = g := by
    funext z
    by_cases hz : z.2.1 = 0
    · simp [stopped,untilSet,hz,hs z (Or.inl hz)]
    by_cases ht : z.2.1 ≤ T
    · unfold stopped
      apply indicator_of_mem
      exact ⟨bot_lt_iff_ne_bot.mpr hz, WithTop.coe_le_coe.mpr ht⟩
    · simp [stopped,untilSet,ht,hs z (Or.inr (lt_of_not_ge ht))]
  refine (square_process hi hp hf T).trans ((D.process_ae hp hf T).trans ?_)
  rw [D.integral_congr (hp.stopped hT) (stopped_memLp hT hf) hp hf (EventuallyEq.of_eq he)]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem square_toReal {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    (∫⁻ ω, ‖f ω‖ₑ ^ (2:ℕ) ∂μ) = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  apply lintegral_congr
  intro p
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem terminal_square (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hf : MemLp g 2 (P.prod (intensity a))) (T : ℝ≥0)
    (hs : ∀ z, z.2.1 = 0 ∨ T < z.2.1 → g z = 0) :
    (∫⁻ ω, ‖I T ω‖ₑ ^ (2:ℕ) ∂P) = ∫⁻ z, ‖g z‖ₑ ^ (2:ℕ) ∂P.prod (intensity a) := by
  rw [lintegral_congr_ae ((square_terminal hi hp hf T hs).mono
    (fun ω hw => by rw [hw])), square_toReal (Lp.memLp (D.predictableIntegral hp hf)),
    D.predictable_isometry hp hf, square_toReal hf]

/-- Strong scalar Doob L2, for the actual original process (not merely a
weak tail bound). This will be added over all Hilbert coordinates. -/
theorem peak_square (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hp : MarkedPredictable F g) (hf : MemLp g 2 (P.prod (intensity a)))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => I t ω)) (T : ℝ≥0) :
    (∫⁻ ω, (⨆ t ≤ T, ‖I t ω‖ₑ) ^ (2:ℕ) ∂P) ≤
        4 * ∫⁻ z, ‖g z‖ₑ ^ (2:ℕ) ∂P.prod (intensity a) := by
  obtain ⟨E,hE,h0,hd,hb⟩ := Unified.Theory11.marked_maximal F D hp hf hc
    (square_process hi hp hf) T
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (E ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hd] with ω hw
      have hh : (⨆ t ≤ T, ‖I t ω‖ₑ) ≤ ENNReal.ofReal (Real.sqrt (E ω)) := by
        apply iSup₂_le
        intro t ht
        rw [Real.eNorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        have hs := Real.sq_sqrt (h0 ω)
        nlinarith [hw t ht, Real.sqrt_nonneg (E ω), abs_nonneg (I t ω), sq_abs (I t ω)]
      refine (pow_le_pow_left' hh 2).trans_eq ?_
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (h0 ω)]
    _ = ENNReal.ofReal (∫ ω,E ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ h0)).symm
    _ ≤ ENNReal.ofReal (4 * ∫ z, g z ^ 2 ∂P.prod (intensity a)) :=
      ENNReal.ofReal_le_ofReal hb
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ← square_toReal hf]
      norm_num
#print axioms globalLocalization
#print axioms IsIntegral.localized_eq
#print axioms MarkedPRM.localized_of_square
#print axioms stopped_memLp
#print axioms MarkedPRM.predictable_isometry
#print axioms Unified.Theory11.marked_maximal
end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.before_stop
#print axioms SHEG14.StoppedSquare.square_process
#print axioms SHEG14.StoppedSquare.terminal_square
#print axioms SHEG14.StoppedSquare.peak_square
