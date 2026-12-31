import Unified.Local16.BiasedHitObserved14
import Unified.Local16.BiasedHitError14

/- The same physical driver and the same pair of starts give both the
   ordinary one-time kernel and the mass-biased law at time 2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Local16 Unified.Local16.Window05
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {N : ℕ} {v : Fin N → ℝ≥0} {H : Fin N → Set Ω} {T : ℝ≥0} {J : Set ℝ}
    {ζ τ C err d : ℝ}

variable {π₀ : ProbabilityMeasure ℝ}

/-- The ordinary regularized terminal laws at every deterministic start,
    chosen from the actual restart theorem on this very driver. -/
def ordinary (hY : SchemePath D b.scheme γ ν Y w) : ℝ≥0 → Laplace30.Terminal :=
  (Hit27.actual_restart (B:=b) hY).choose

theorem ordinary_actual (hY : SchemePath D b.scheme γ ν Y w) :
    Hit27.Actual D b γ Y (ordinary (b:=b) hY) :=
  (Hit27.actual_restart (B:=b) hY).choose_spec

/-- Any simultaneous realization of the ordinary marginals gives the same
    law, by uniqueness on the original space for each deterministic start. -/
theorem ordinary_eq (hY : SchemePath D b.scheme γ ν Y w)
    {K : ℝ≥0 → Laplace30.Terminal} (hK : Hit27.Realized D b γ K) :
    ordinary (b:=b) hY = K := by
  funext t η
  obtain ⟨U,u,hU,hu⟩ := (ordinary_actual (b:=b) hY).realization η
  obtain ⟨V,z,hV,hz⟩ := hK η
  rw [← hu,← hz]
  exact Measure.map_congr ((Strong.pathwise_unique (b:=b) hU hV).mono fun _ h => h.1 t)

/-- The normalized difference is a probability measure Q-almost surely,
    simultaneously for every observation up to the change-of-law time. -/
theorem sampling_profiles
    (hX : SchemePath D b.scheme γ (upper ν d π₀) X u) (hY : SchemePath D b.scheme γ ν Y w)
    (hd : 0 < d) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y d) 2, ∀ t ≤ 2,
      IsProbabilityMeasure (gapProbability X Y t ω) := by
  have ho := Strong.pathwise_order (b:=b) hY hX (upper_order ν d π₀)
  have hx := (Strong.path_equation hX).2.1
  have hy := (Strong.path_equation hY).2.1
  have h0 : ∀ᵐ ω ∂P, ratio X Y d 0 ω = 1 := by
    filter_upwards [hx.initial,hy.initial] with ω h k
    rw [ratio,massDifference,h,k,upper_mass ν hd π₀,div_self hd.ne']
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun t => ratio X Y d t ω) := by
    have hm := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
    filter_upwards [hx.cadlag,hy.cadlag] with ω h k
    exact ((h.continuous_comp hm).sub (k.continuous_comp hm)).continuous_comp
      (continuous_id.div_const d)
  have hpos := Bias.positive (sampling_ratio_martingale hX hY d) (ratio_nonneg ho hd) hc h0 2
  have hac : Bias.law P (ratio X Y d) 2 ≪ P := withDensity_absolutelyContinuous _ _
  filter_upwards [ho.filter_mono hac.ae_le,hpos] with ω hw hp t ht
  obtain ⟨q,hq,hqt⟩ := hp
  have hr : 0 < massDifference X Y ω t / d := hq.trans_le (hqt t ht).1
  exact gapProbability_prob (hw t) (by simpa using (lt_div_iff₀ hd).mp hr)

theorem sampling_gates
    (hX : SchemePath D b.scheme γ (upper ν d π₀) X u) (hY : SchemePath D b.scheme γ ν Y w)
    (hd : 0 < d) (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hJ : MeasurableSet J) (ζ : ℝ) :
    let Q := Bias.law P (ratio X Y d) 2
    IsProbabilityMeasure Q ∧ IsStoppingTime F (stopped v H) ∧
      (∀ i, MeasurableSet[F (v i)] {ω | κ H ω = ↑i}) ∧
      MeasurableSet[F T] {ω | κ H ω = ⊤} ∧ MeasurableSet[F T] (hit H) ∧
      MeasurableSet[F T] (low X T J ζ) ∧ Measurable[F T] (observed X Y T J ζ H) ∧
      Integrable (observed X Y T J ζ H) Q := by
  intro Q
  have hle := upper_order ν d π₀
  have ho := Strong.pathwise_order (b:=b) hY hX hle
  have hx := (Strong.path_equation hX).2.1.adapted
  have hy := (Strong.path_equation hY).2.1.adapted
  let hQ : IsProbabilityMeasure Q :=
    actual_bias_probability (b:=b) hX hY hle hd (upper_mass ν hd π₀)
  exact ⟨hQ,isStoppingTime hv hH,κ_gate hv hH,κ_miss_gate hH hvt,hit_at_terminal hH hvt,
    low_meas hx hJ,observed_measurable hx hy ho hH hvt hJ ζ,
    observed_integrable Q hx hy ho hH hvt hJ ζ⟩

/-- Any supplied uniform error is preserved with no factor depending
    on the number of grid points. The observable uses the original π. -/
theorem biased_hit_low_mass_real
    (adm : RootAux.Admissible α γ)
    (hX : SchemePath D b.scheme γ (upper ν d π₀) X u) (hY : SchemePath D b.scheme γ ν Y w)
    (hd : 0 < d) (hζ : 0 < ζ) (hτ : 0 < τ) (hC : 0 ≤ C) (he : 0 ≤ err)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (hT : T ≤ 2) (hJ : MeasurableSet J)
    (hshort : ∀ i, Hit27.ShortError (ordinary (b:=b) hY (T-v i)) (laplaceFunction J ζ)
      ((T-v i:ℝ≥0):ℝ) (massPower α γ) C err) :
    let Q := Bias.law P (ratio X Y d) 2
    (∫ ω, observed X Y T J ζ H ω ∂Q) ≤
      (Real.exp 1*C)*ζ*τ^(-massPower α γ)*Q.real (hit H) + Real.exp 1*ζ*(err/d) := by
  intro Q
  have hle := upper_order ν d π₀
  have ho := Strong.pathwise_order (b:=b) hY hX hle
  let : IsProbabilityMeasure Q := actual_bias_probability (b:=b) hX hY hle hd (upper_mass ν hd π₀)
  have hx := (Strong.path_equation hX).2.1.adapted
  have hy := (Strong.path_equation hY).2.1.adapted
  rw [observed_integral Q hx hy ho hH hvt hJ ζ]
  have hb := biased_hit_low_mass_fixed_ordinary adm hX hY hle hd v H T J hJ ζ τ C err
    hζ hτ hC he hv hH hvt hδ hT _ (ordinary_actual (b:=b) hY).realization hshort
  have hfin := ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r:=Real.exp 1*ζ*C*τ^(-massPower α γ))) (measure_ne_top Q (hit H))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) hb
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  rw [show Real.exp 1*C*ζ = Real.exp 1*ζ*C by ring]
  exact hr

/-- A finite estimate with the actual least error. No asymptotic
    short-Laplace assertion is needed to state or prove this inequality. -/
theorem biased_hit_low_mass_finite
    (adm : RootAux.Admissible α γ)
    (hX : SchemePath D b.scheme γ (upper ν d π₀) X u) (hY : SchemePath D b.scheme γ ν Y w)
    (hd : 0 < d) (hζ : 0 < ζ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (hT : T ≤ 2) (hJ : MeasurableSet J) :
    let Q := Bias.law P (ratio X Y d) 2
    let ε := gridError (ordinary (b:=b) hY) v T (laplaceFunction J ζ) (massPower α γ) C
    (∫ ω, observed X Y T J ζ H ω ∂Q) ≤
      (Real.exp 1*C)*ζ*τ^(-massPower α γ)*Q.real (hit H) + Real.exp 1*ζ*(ε/d) := by
  exact biased_hit_low_mass_real (b:=b) adm hX hY hd hζ hτ hC (gridError_spec hC).1
    hv hH hvt hδ hT hJ (gridError_spec hC).2

#print axioms ordinary_actual
#print axioms ordinary_eq
#print axioms sampling_profiles
#print axioms sampling_gates
#print axioms biased_hit_low_mass_real
#print axioms biased_hit_low_mass_finite
end SHEG14.FirstHit.BallGrid
