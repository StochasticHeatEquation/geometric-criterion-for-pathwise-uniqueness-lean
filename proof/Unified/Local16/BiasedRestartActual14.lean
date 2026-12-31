import Unified.Local16.BiasedRestartRead14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong Group17.StableArray
open G23.JointLaw (Regular whiteRecord WhiteData MarkedData WhiteLaw MarkedLaw)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {γ : ℝ}
    {B : Set ℝ} {ζ : ℝ} {s h : ℝ≥0} {A : Set Ω}

theorem restart_laplace_eq {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {K : Laws E} [IsMarkovKernel K] {f : Reader E} {sol : Family E}
    (hf : RepresentsFamily sol ρ K f) (hB : MeasurableSet B) (hζ : 0 < ζ)
    (hA : MeasurableSet[F s] A) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hi : IndepFun (pastWithEvent A (fun ω => (Y s ω,X s ω))) N P)
    (hX : ∀ᵐ ω ∂P, X (s+h) ω = (f (X s ω,N ω)).val h)
    (hY : ∀ᵐ ω ∂P, Y (s+h) ω = (f (Y s ω,N ω)).val h) :
    (∫⁻ ω in A, lapDiff X Y (s+h) B ζ ω ∂P) =
      ∫⁻ ω in A, ENNReal.ofReal (readerDelta ρ f B ζ h (Y s ω) (X s ω)) ∂P := by
  have he : lapDiff X Y (s+h) B ζ =ᵐ[P] fun ω => readerDiff f B ζ h ((Y s ω,X s ω),N ω) := by
    filter_upwards [hX,hY] with ω hX hY
    simp only [lapDiff,obs,readerDiff,stateLaplace,hX,hY]
  rw [lintegral_congr_ae (ae_restrict_of_ae he),restart_set_integral (F.le _ _ hA)
    (((hy s).prodMk (hx s)).mono (F.le s) le_rfl) hN hi (readerDiff f B ζ h) (readerDiff_meas hf.measurable hB ζ h)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ho] with ω hw
  exact readerDiff_eq hf hB hζ h (Y s ω) (X s ω) (hw s)

theorem white_actual_restart (W : WhiteNoise P F) {b : Regular 2}
    (hg : RootAux.Admissible 2 γ) (hX : WhitePath W b.val γ μ X u)
    (hY : WhitePath W b.val γ ν Y v)
    (hord : ν.toMeasure ≤ μ.toMeasure) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b γ) ρ K f ∧
      (∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) ∧
      ∀ (s h : ℝ≥0) (A : Set Ω), MeasurableSet[F s] A → ∀ (B : Set ℝ), MeasurableSet B →
        ∀ ζ : ℝ, 0 < ζ →
        (∫⁻ ω in A, lapDiff X Y (s+h) B ζ ω ∂P) =
          ∫⁻ ω in A, ENNReal.ofReal (readerDelta ρ f B ζ h (Y s ω) (X s ω)) ∂P := by
  obtain ⟨ρ,hρ,K,hK,f,hf,_,ha⟩ := white_regular_input.{w} b hg
  have hXR := (((ha W).2 μ).2.2.2.1 hX)
  have hYR := (((ha W).2 ν).2.2.2.1 hY)
  have ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ) := by
    filter_upwards [hXR.1,hYR.1,((ha W).2 ν).2.2.2.2 μ hord] with ω hx hy hw t
    rw [← hx t,← hy t]
    exact hw t
  refine ⟨ρ,hρ,K,hK,f,hf,ho,?_⟩
  intro s h A hA B hB ζ hζ
  have hp := (ha (Shift.white W s)).1
  have hN : MeasurePreserving (futureWhite W s) P ρ := by
    rw [white_future_eq_shift]
    exact hp
  have hpast := pastWithEvent_meas s hA ((hY.data.adapted s).prodMk (hX.data.adapted s))
  have hi := white_future_full_indep W s hpast
  exact restart_laplace_eq hf hB hζ hA hX.data.adapted hY.data.adapted ho hN hi
    ((hXR.2 s).mono fun _ hw => hw h) ((hYR.2 s).mono fun _ hw => hw h)

theorem marked_actual_restart {a : Index} (D : MarkedPRM a P F) {b : Regular a.val}
    (hg : RootAux.Admissible a.val γ) (hX : MarkedPath D b.val γ μ X u)
    (hY : MarkedPath D b.val γ ν Y v)
    (hord : ν.toMeasure ≤ μ.toMeasure) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=a) b γ) ρ K f ∧
      (∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) ∧
      ∀ (s h : ℝ≥0) (A : Set Ω), MeasurableSet[F s] A → ∀ (B : Set ℝ), MeasurableSet B →
        ∀ ζ : ℝ, 0 < ζ →
        (∫⁻ ω in A, lapDiff X Y (s+h) B ζ ω ∂P) =
          ∫⁻ ω in A, ENNReal.ofReal (readerDelta ρ f B ζ h (Y s ω) (X s ω)) ∂P := by
  obtain ⟨ρ,hρ,K,hK,f,hf,_,ha⟩ := marked_regular_input.{w} a b hg
  have hXR := (((ha D).2 μ).2.2.2.1 hX)
  have hYR := (((ha D).2 ν).2.2.2.1 hY)
  have ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ) := by
    filter_upwards [hXR.1,hYR.1,((ha D).2 ν).2.2.2.2 μ hord] with ω hx hy hw t
    rw [← hx t,← hy t]
    exact hw t
  refine ⟨ρ,hρ,K,hK,f,hf,ho,?_⟩
  intro s h A hA B hB ζ hζ
  have hp := (ha (Shift.prm D s)).1
  have hN : MeasurePreserving (futureArray D s) P ρ := by
    exact hp.congr (futureArray_meas_filtered D s) (marked_future_eq_shift D s).symm
  have hpast := pastWithEvent_meas s hA ((hY.data.adapted s).prodMk (hX.data.adapted s))
  have hi := marked_future_full_indep D s hpast
  exact restart_laplace_eq hf hB hζ hA hX.data.adapted hY.data.adapted ho hN hi
    ((hXR.2 s).mono fun _ hw => hw h) ((hYR.2 s).mono fun _ hw => hw h)

theorem sampling_ratio_martingale {a : ℝ} {L : ClockRoot.Driver P F a}
    {c : SHEClosed.Conditional.Scheme a} (hX : SchemePath L c γ μ X u)
    (hY : SchemePath L c γ ν Y v) (d : ℝ) : Martingale (ratio X Y d) F P := by
  have hx := (regularized_bounds hX (B:=μ.mass) le_rfl).1.heat.martingale
  have hy := (regularized_bounds hY (B:=ν.mass) le_rfl).1.heat.martingale
  have he : ratio X Y d = d⁻¹ • (RegularizedBounds.mass X-RegularizedBounds.mass Y) := by
    funext t ω
    simp only [ratio,massDifference,RegularizedBounds.mass,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he]
  exact (hx.sub hy).smul _

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.restart_laplace_eq
#print axioms SHEG14.FirstHit.white_actual_restart
#print axioms SHEG14.FirstHit.marked_actual_restart
#print axioms SHEG14.FirstHit.sampling_ratio_martingale
