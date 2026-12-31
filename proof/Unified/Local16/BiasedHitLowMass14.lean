import Unified.Local16.BiasedFirstHit14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P]
    {n : ℕ} {v : Fin n → ℝ≥0} {H : Fin n → Set Ω}
    {X Y : Paths.Process Ω} {T U : ℝ≥0} {ζ d : ℝ} {B : Set ℝ}

def obs (X : Paths.Process Ω) (T : ℝ≥0) (B : Set ℝ) (ω : Ω) : ℝ :=
  ((X T ω : Measure ℝ) B).toReal

def low (X : Paths.Process Ω) (T : ℝ≥0) (B : Set ℝ) (ζ : ℝ) : Set Ω :=
  {ω | obs X T B ω ≤ ζ}

def lapDiff (X Y : Paths.Process Ω) (T : ℝ≥0) (B : Set ℝ) (ζ : ℝ) (ω : Ω) :=
  ENNReal.ofReal (Real.exp (-obs Y T B ω/ζ)-Real.exp (-obs X T B ω/ζ))

def testOne (B : Set ℝ) : ℝ → ℝ≥0∞ := B.indicator (fun _ => 1)

theorem obs_meas (hx : Adapted F X) (hB : MeasurableSet B) : Measurable[F T] (obs X T B) :=
  ((Measure.measurable_coe hB).comp (measurable_subtypeVal.comp (hx T))).ennreal_toReal

theorem low_meas (hx : Adapted F X) (hB : MeasurableSet B) :
    MeasurableSet[F T] (low X T B ζ) := measurableSet_le (obs_meas hx hB) measurable_const

theorem gap_eval (hB : MeasurableSet B)
    (ho : (Y T ω : Measure ℝ) ≤ (X T ω : Measure ℝ)) :
    (gapState X Y T ω : Measure ℝ) B = ENNReal.ofReal (obs X T B ω - obs Y T B ω) := by
  have h := ho B
  change ((X T ω : Measure ℝ) - (Y T ω : Measure ℝ)) B = _
  unfold obs
  rw [Measure.sub_apply hB ho,← ENNReal.toReal_sub_of_le h (measure_ne_top _ _),
    ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _))]

theorem gap_low_bound (hζ : 0 < ζ) (hB : MeasurableSet B)
    (ho : (Y T ω : Measure ℝ) ≤ (X T ω : Measure ℝ))
    (hl : ω ∈ low X T B ζ) :
    (gapState X Y T ω : Measure ℝ) B ≤ ENNReal.ofReal (Real.exp 1*ζ) * lapDiff X Y T B ζ ω := by
  have he : obs Y T B ω ≤ obs X T B ω :=
    ENNReal.toReal_mono (measure_ne_top _ _) (ho B)
  have hh := exp_low_mass hζ ENNReal.toReal_nonneg he hl
  rw [gap_eval hB ho,lapDiff,← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hζ.le)]
  exact ENNReal.ofReal_le_ofReal hh

theorem lintegral_testOne (μ : Measure ℝ) (hB : MeasurableSet B) :
    ∫⁻ y, testOne B y ∂μ = μ B := by rw [testOne,lintegral_indicator hB,setLIntegral_one]

/-- Exact low-mass likelihood cancellation at each original grid cut. The
only conditional premise is the actual restart Laplace bound on that cut. -/
theorem low_one_cut (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hζ : 0 < ζ) (hm : Martingale (ratio X Y d) F P)
    (hB : MeasurableSet B) {A : Set Ω} {s : ℝ≥0}
    (hA : MeasurableSet[F s] A) (hs : s ≤ T) (hT : T ≤ U)
    {C err : ℝ≥0∞}
    (hLap : (∫⁻ ω in A, lapDiff X Y T B ζ ω ∂P) ≤
      C * (∫⁻ ω in A, ENNReal.ofReal (massDifference X Y ω s) ∂P) + err * P A) :
    let Q := Bias.law P (ratio X Y d) U
    (∫⁻ ω in A ∩ low X T B ζ, normalized X Y T (testOne B) ω ∂Q) ≤
      (ENNReal.ofReal (Real.exp 1*ζ)*C)*Q A +
      (ENNReal.ofReal (Real.exp 1*ζ)*(ENNReal.ofReal d)⁻¹*err)*P A := by
  let Q := Bias.law P (ratio X Y d) U
  have hAl : MeasurableSet[F T] (A ∩ low X T B ζ) := (F.mono hs _ hA).inter (low_meas hx hB)
  have htest : Measurable (testOne B) := measurable_const.indicator hB
  have hfin : (ENNReal.ofReal d)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne'
  have hE : ∀ᵐ ω ∂P.restrict (A ∩ low X T B ζ),
      (gapState X Y T ω : Measure ℝ) B ≤ ENNReal.ofReal (Real.exp 1*ζ) * lapDiff X Y T B ζ ω := by
    filter_upwards [ae_restrict_of_ae ho,ae_restrict_mem (F.le _ _ hAl)] with ω hw hω
    exact gap_low_bound hζ hB (hw T) hω.2
  have hL : (∫⁻ ω in A ∩ low X T B ζ, (gapState X Y T ω : Measure ℝ) B ∂P) ≤
      ENNReal.ofReal (Real.exp 1*ζ) * (∫⁻ ω in A, lapDiff X Y T B ζ ω ∂P) := by
    refine (lintegral_mono_ae hE).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl) _
  have hQ : Q A = (∫⁻ ω in A, ENNReal.ofReal (massDifference X Y ω s) ∂P) /
      ENNReal.ofReal d := by
    change Bias.law P (fun t ω => massDifference X Y ω t / d) U A = _
    exact (bias_mass_event hd hm (ho.mono fun ω hw t =>
      by apply sub_nonneg.mpr; apply NNReal.coe_le_coe.mpr; rw [← ENNReal.coe_le_coe,
        FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]; exact hw t univ) (hs.trans hT) hA)
  change _ ≤ _ + _
  rw [project_normalized hx hy ho hd hm hT hAl htest]
  simp_rw [lintegral_testOne _ hB]
  calc
    _ ≤ (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal (Real.exp 1*ζ) *
        ((∫⁻ ω in A, lapDiff X Y T B ζ ω ∂P))) := mul_le_mul_right hL _
    _ ≤ (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal (Real.exp 1*ζ) *
        (C * (∫⁻ ω in A, ENNReal.ofReal (massDifference X Y ω s) ∂P) + err * P A)) :=
      mul_le_mul_right (mul_le_mul_right hLap _) _
    _ = _ := by rw [hQ,div_eq_mul_inv,mul_add,mul_add]; ac_rfl

/-- Finite first-hit aggregate of the exact cut bound. The same original
law Q and the actual original normalized difference measure are used at all
cuts; there is no changed measure on individual grid events. -/
theorem low_grid (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hζ : 0 < ζ) (hm : Martingale (ratio X Y d) F P)
    (hB : MeasurableSet B) (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hT : T ≤ U) {C err : ℝ≥0∞}
    (hLap : ∀ i, (∫⁻ ω in first H i, lapDiff X Y T B ζ ω ∂P) ≤
      C * (∫⁻ ω in first H i, ENNReal.ofReal (massDifference X Y ω (v i)) ∂P) +
      err * P (first H i)) :
    let Q := Bias.law P (ratio X Y d) U
    (∫⁻ ω in hit H ∩ low X T B ζ, normalized X Y T (testOne B) ω ∂Q) ≤
      (ENNReal.ofReal (Real.exp 1*ζ)*C)*Q (hit H) +
      (ENNReal.ofReal (Real.exp 1*ζ)*(ENNReal.ofReal d)⁻¹*err) := by
  let Q := Bias.law P (ratio X Y d) U
  let L := low X T B ζ
  have hfirst (i : Fin n) : MeasurableSet (first H i) := F.le _ _ (first_meas hv hH i)
  have hl : MeasurableSet L := F.le _ _ (low_meas hx hB)
  have hpart : (⋃ i, first H i ∩ L) = hit H ∩ L := by
    rw [← iUnion_inter,first_union]
  have hdis : Pairwise (fun i j => Disjoint (first H i ∩ L) (first H j ∩ L)) :=
    fun i j hij => (first_disjoint H hij).mono inter_subset_left inter_subset_left
  change _ ≤ _ + _
  rw [← hpart,lintegral_iUnion (fun i => (hfirst i).inter hl) hdis,tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => low_one_cut hx hy ho hd hζ hm hB
      (first_meas hv hH i) (hvt i) hT (hLap i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hQ : ∑ i, Q (first H i) = Q (hit H) := by
    simpa only [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      (first_integral Q hfirst (fun _ => (1:ℝ≥0∞))).symm
  have hP : ∑ i, P (first H i) = P (hit H) := by
    simpa only [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      (first_integral P hfirst (fun _ => (1:ℝ≥0∞))).symm
  rw [hQ,hP]
  exact add_le_add_right (mul_le_of_le_one_right' (show P (hit H) ≤ 1 from (measure_mono (subset_univ _)).trans_eq measure_univ)) _

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.gap_low_bound
#print axioms SHEG14.FirstHit.low_one_cut
#print axioms SHEG14.FirstHit.low_grid
