import CMReaderProfile

/-! Conditional reduction for the Gaussian branch, using the genuine
normalized, restarted white noise for both stochastic integral obligations.
The normalized equation, its source bounds and the backward short-time
moments are stated explicitly. No success or terminal estimates are assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z Prefix)
open scoped Unified.Conv

set_option maxHeartbeats 4300000 in
theorem gaussian_from_equation
    (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w)
    {x k C q U D b θ : ℝ} {N : ℕ} (eq : (h:ℝ) = b^N)
    (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k) (hc : 0 ≤ C) (hu : 1 ≤ U)
    (hq : 2*γ < q) (hqa : q < 2) (ht : 0 ≤ θ) (ht' : θ < 1) (hd : 0 ≤ D)
    (start : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
       gridStart x k b C N (atState r μ s (whiteRecord W ω)))
    (hm : ∀ i ≤ N,
      let g := fun ω => lossAt x k b q N i (atState r μ s (whiteRecord W ω))
        (atState r μ (s+h) (whiteRecord W ω))
      Integrable g P ∧ ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) → P[g | F s] ω ≤ D*θ^i)
    {S : Kernel Ω Z} {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] {β : HilbertBasis ι ℝ ℝ}
    (d : Source.Moment.Data P (originalZoom F s hh) 2 γ q 1 S
      (relative W r μ s h k x w) u H J M)
    (j : Tail.Walsh (Zoom.noise (newWhite W s) hh x) β d.coeff d.clock J)
    (z : Tail.Walsh (Zoom.noise (newWhite W s) hh x) Conv.basis (Pair.heat_pred d.coeff 1)
      (Pair.heat_fin (by norm_num : (0:ℝ)<2) d.clock) M)
    (weak : Prefix S P (relative W r μ s h k x w) 1
      ((SHEUnified.Group11.Source.WhiteData.through (Zoom.noise (newWhite W s) hh x)
        d.coeff d.energy).noise 1))
    (hs : supportedBox P S)
    {c δ A B ε p R : ℝ} {L : ℝ≥0∞} (hL : L ≠ ∞)
    (ha : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      c ≤ (condLExp (F s) P (fun z => S z univ) ω).toReal ∧
      condLExp (F s) P (fun z => S z univ ^ q) ω ≤ L)
    (budget_ok : budget c (outputBound (Pair.price 1 2 γ q (Pair.whiteK q)) L)
      q δ A B ε p R)
    (hcap : profileBudget b k C q D θ / U^q ≤ ε) :
    let t := s+h
    let E := physical s h x
    let X := atState r μ t
    let Y := X ∘ edit E
    let Δ := delta w X Y
    let M := normMass h (k+1/2) Δ
    let J := normFourth h (k+1/2) x Δ
    let H := failed h x k U X Δ
    ∃ Z : WhiteData → ℝ, Measurable[arrayPast W t] Z ∧
      (∀ᵐ ω ∂P, Z (whiteRecord W ω) = W.value E ω / Real.sqrt (volume.real E.carrier)) ∧
      let S := plus E Z w R (good M J H δ A B)
      let T := minus E S
      let L := weight Z T
      MeasurableSet[arrayPast W t] S ∧ MeasurableSet[arrayPast W t] T ∧
      @Measurable _ _ (arrayPast W t) (arrayPast W t) (edit E) ∧
      @Measurable _ _ (arrayPast W t) (arrayPast W t) (undo E) ∧
      Function.LeftInverse (undo E) (edit E) ∧ Function.RightInverse (undo E) (edit E) ∧
      Set.InjOn (edit E) S ∧ T = edit E '' S ∧
      1 ≤ cap R ∧ Measurable L ∧ (∀ z, 0 ≤ L z) ∧ (∀ z ∉ T, L z = 0) ∧
      (∀ z ∈ T, (cap R)⁻¹ ≤ L z ∧ L z ≤ cap R) ∧
      (∀ d : WhiteData → ℝ, Measurable d → (∃ b, ∀ z, ‖d z‖ ≤ b) →
        Integrable (S.indicator (d ∘ edit E)) ρ ∧ Integrable (fun z => L z * d z) ρ ∧
        (∫ z, S.indicator (d ∘ edit E) z ∂ρ) = ∫ z, L z * d z ∂ρ) ∧
      (∀ᵐ ω ∂P, {ω | 0 < w (whiteRecord W ω)}.indicator (fun _ => p/2) ω ≤
        P[ticket W S | F s] ω) ∧
      (∀ z ∈ S, w (edit E z) = w z ∧ Z (edit E z) = Z z + 1 ∧
        let η := (Y z).toMeasure - (X z).toMeasure
        0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure ∧
        η + (X z).toMeasure = (Y z).toMeasure ∧
        0 < η.real univ ∧ (h:ℝ)^(k+1/2)*δ ≤ η.real univ ∧ η.real univ ≤ (h:ℝ)^(k+1/2)*A ∧
        Integrable (fun y => |y-x|^4) η ∧
        (η.real univ)⁻¹ * fourth x η ≤ (B/δ)*(h:ℝ)^2 ∧ X z ∈ profile h x k U) ∧
      (∀ᵐ ω ∂P, ∀ u,
        atState r μ (t+u) (whiteRecord W ω) =
          (r (X (whiteRecord W ω),whiteRecord (newWhite W t) ω)).val u ∧
        atState r μ (t+u) (edit E (whiteRecord W ω)) =
          (r (Y (whiteRecord W ω),whiteRecord (newWhite W t) ω)).val u) := by
  have h1 : 1 < q := by linarith [hγ.1]
  have hp := reader_profile W hξ hγ hr μ s mw eq hb hb' hk hc (zero_lt_one.trans_le hu)
    (zero_lt_one.trans h1) ht ht' hd start hm
  have hst := white_source_statistics (W:=Zoom.noise (newWhite W s) hh x)
    (b:=β) d hγ.1 hγ.2 hq hqa j z weak hs
  apply gaussian_local_from_estimates W hξ hγ hr μ s hh x (k+1/2) k U mw h1 budget_ok
  apply terminal_reader W hξ hγ hr μ s hh k x U mw h1.le hL hst d.moment.ne ha
  filter_upwards [hp] with ω hω hw
  exact (hω hw).trans hcap

end DotCM.Mix
#check @DotCM.Mix.gaussian_from_equation
#print axioms DotCM.Mix.gaussian_from_equation
