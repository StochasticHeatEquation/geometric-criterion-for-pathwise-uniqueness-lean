import Unified.DotTakeover.G04Laplace.G04BoundedWeightL1R3
import Unified.DotTakeover.G04Laplace.G04DensityPairWeightR2
import Unified.DotTakeover.G04Laplace.G04FixedHeatZeroR2
import Unified.DotTakeover.G04Laplace.G04HeatPowerZeroR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Set Ω}

def zeroLaplace (u : Ω × ℝ → ℝ) (g : ℝ → ℝ) (ω : Ω) : ℝ :=
    Real.exp (-(∫⁻ x, ENNReal.ofReal (u (ω,x)*g x)).toReal)

theorem zeroLaplace_meas (u : Ω × ℝ → ℝ) (hu : Measurable u) (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (zeroLaplace u g) :=
  ((hu.mul (hg.comp measurable_snd)).ennreal_ofReal.lintegral_prod_right').ennreal_toReal.neg.exp

theorem zeroLaplace_bounds (u : Ω × ℝ → ℝ) (g : ℝ → ℝ) (ω : Ω) :
    zeroLaplace u g ω ∈ Icc (0:ℝ) 1 :=
  ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

theorem density_zeroLaplace_L1 (u : Ω × ℝ → ℝ) (hu : Measurable u) (hun : ∀ z, 0 ≤ u z)
    (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g) (hgn : ∀ x, 0 ≤ g x)
    (G : ℕ → ℝ → ℝ) (hG : ∀ n, Measurable (G n)) (hGi : ∀ n, Integrable (G n))
    (hGn : ∀ n x, 0 ≤ G n x) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal (u (ω,x)) ∂P) ≤ ENNReal.ofReal K)
    (hlim : Tendsto (fun n => ∫ x, |G n x-g x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |zeroLaplace u (G n) ω-zeroLaplace u g ω| ∂P) atTop (𝓝 0) := by
  have hi := (density_pair_joint_integrable u hu hun g hg hgi hgn hK hm).1.prod_right_ae
  have hI (n : ℕ) := (density_pair_joint_integrable u hu hun (G n) (hG n) (hGi n) (hGn n) hK hm).1.prod_right_ae
  have he (n : ℕ) :
      (∫ ω, |zeroLaplace u (G n) ω-zeroLaplace u g ω| ∂P) =
      ∫ ω, |Real.exp (-(∫ x, u (ω,x)*G n x)) - Real.exp (-(∫ x, u (ω,x)*g x))| ∂P := by
    apply integral_congr_ae
    filter_upwards [hi,hI n] with ω hiω hIω
    rw [zeroLaplace,zeroLaplace,← ofReal_integral_eq_lintegral_ofReal hIω (ae_of_all _ fun x => mul_nonneg (hun _) (hGn n x)),
      ← ofReal_integral_eq_lintegral_ofReal hiω (ae_of_all _ fun x => mul_nonneg (hun _) (hgn x)),
      ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hun _) (hGn n x)),
      ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hun _) (hgn x))]
  simpa only [he] using density_pair_weight_L1 u hu hun g hg hgi hgn G hG hGi hGn hK hm hlim

theorem first_moment_from_q {u : Ω × ℝ → ℝ} {q K : ℝ}
    (hu : Measurable u) (hun : ∀ z, 0 ≤ u z) (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hm : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P) ≤ ENNReal.ofReal K) :
    ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal (u (ω,x)) ∂P) ≤ ENNReal.ofReal (1+K) := by
  filter_upwards [hm] with x hx
  have hle (ω : Ω) : u (ω,x) ≤ 1+(u (ω,x))^q := by
    rcases le_or_gt (u (ω,x)) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (hun _) _))
    · have he := Real.rpow_le_rpow_of_exponent_le h.le hq
      simpa only [Real.rpow_one] using he.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1+(u (ω,x))^q) ∂P :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hle ω)
    _ = 1 + ∫⁻ ω, ENNReal.ofReal ((u (ω,x))^q) ∂P := by
      simp_rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hun _) _)]
      rw [lintegral_add_left measurable_const,lintegral_const,ENNReal.ofReal_one,measure_univ,mul_one]
    _ ≤ _ := by rw [ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]; gcongr

variable {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {t : ℝ≥0} {q K : ℝ}

theorem zeroLag_weight_of_density (hX : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hden : ∀ᵐ ω ∂P, (X t ω).toMeasure = Paths.densityMeasure (u t ω))
    (ν : FiniteMeasure ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g)
    (hgn : ∀ x, 0 ≤ g x)
    (hν : ν.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hmom : ∀ᵐ x ∂volume, (∫⁻ ω, ENNReal.ofReal ((u t ω x:ℝ)^q) ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => ∫ ω, |Real.exp (-pair (zeroLag n) (X t ω) ν) -
       zeroLaplace (fun z => (u t z.1 z.2:ℝ)) g ω| ∂P) atTop (𝓝 0) := by
  let U (z : Ω × ℝ) := (u t z.1 z.2:ℝ)
  let A (n : ℕ) (x : ℝ) := HeatStart.evolve ν (zeroLag n) x
  have hU := field_slice_meas hu t
  have hA (n : ℕ) : Measurable (A n) := (Mild.evolve_bounded ν (zeroLag_pos n)).1.measurable
  have hAi (n : ℕ) : Integrable (A n) := HeatStart.integrable ν (zeroLag_pos n)
  have hm := first_moment_from_q hU (fun _ => NNReal.coe_nonneg _) hq hK hmom
  have ht := density_zeroLaplace_L1 U hU (fun _ => NNReal.coe_nonneg _) g hg hgi hgn A hA hAi
    (fun _ _ => HeatStart.nonneg _ _ _) (K:=1+K) (by positivity) hm
    (evolve_density_L1_zeroLag hν hgn hg hgi)
  have he (n : ℕ) : ∀ᵐ ω ∂P, Real.exp (-pair (zeroLag n) (X t ω) ν) = zeroLaplace U (A n) ω := by
    have hi := (density_pair_joint_integrable U hU (fun _ => NNReal.coe_nonneg _) (A n) (hA n) (hAi n)
      (fun _ => HeatStart.nonneg _ _ _) (K:=1+K) (by positivity) hm).1.prod_right_ae
    filter_upwards [hden,hi] with ω hd hI
    have hmeas : Measurable (fun x => (u t ω x:ℝ)) := hU.comp measurable_prodMk_left
    unfold pair zeroLaplace
    rw [hd,density_ofReal_eq,integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have heq : (∫ x, (ENNReal.ofReal (u t ω x:ℝ)).toReal • HeatStart.evolve ν (zeroLag n) x) =
        ∫ x, U (ω,x)*A n x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (ENNReal.ofReal (u t ω x:ℝ)).toReal • HeatStart.evolve ν (zeroLag n) x = U (ω,x)*A n x
        rw [ENNReal.toReal_ofReal (NNReal.coe_nonneg _),smul_eq_mul]
    rw [heq,← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => mul_nonneg (NNReal.coe_nonneg _) (HeatStart.nonneg _ _ _)),
      ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (NNReal.coe_nonneg _) (HeatStart.nonneg _ _ _))]
  have hread (n : ℕ) :
      (∫ ω, |Real.exp (-pair (zeroLag n) (X t ω) ν)-zeroLaplace U g ω| ∂P) =
      ∫ ω, |zeroLaplace U (A n) ω-zeroLaplace U g ω| ∂P :=
    integral_congr_ae ((he n).mono fun ω hw => by
      change |Real.exp (-pair (zeroLag n) (X t ω) ν)-zeroLaplace U g ω| = |zeroLaplace U (A n) ω-zeroLaplace U g ω|
      rw [hw])
  change Tendsto (fun n => ∫ ω, |Real.exp (-pair (zeroLag n) (X t ω) ν)-zeroLaplace U g ω| ∂P) atTop (𝓝 0)
  simp_rw [hread]
  exact ht

end G04.Dual.Grid
#print axioms G04.Dual.Grid.zeroLaplace_meas
#print axioms G04.Dual.Grid.density_zeroLaplace_L1
#print axioms G04.Dual.Grid.first_moment_from_q
#print axioms G04.Dual.Grid.zeroLag_weight_of_density
