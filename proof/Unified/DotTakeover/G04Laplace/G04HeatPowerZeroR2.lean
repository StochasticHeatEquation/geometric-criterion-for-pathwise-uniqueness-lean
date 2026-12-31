import Unified.DotTakeover.G04Laplace.G04HeatL1ZeroR4
import Unified.DotTakeover.G04Laplace.G04ForwardProfileR3
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace G04.Dual.Smooth

theorem heat_density_mono {μ ν : FiniteMeasure ℝ} {g f : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hν : ν.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ x, 0 ≤ f x) (hmg : Measurable g) (hmf : Measurable f)
    (hig : Integrable g) (hif : Integrable f) (hle : ∀ x, f x ≤ g x)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    HeatStart.evolve ν h x ≤ HeatStart.evolve μ h x := by
  rw [evolve_density_eq hμ hg hmg,evolve_density_eq hν hf hmf,
    ← heatProb_integral hh x f,← heatProb_integral hh x g]
  exact integral_mono (heatProb_integrable hh x hif) (heatProb_integrable hh x hig) hle

theorem heat_density_const_bound {μ : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hg : ∀ x, 0 ≤ g x) (hmg : Measurable g) (hig : Integrable g)
    {K h : ℝ} (hh : 0 < h) (hbound : ∀ x, g x ≤ K) (x : ℝ) :
    HeatStart.evolve μ h x ≤ K := by
  let : IsProbabilityMeasure (heatProb h x) := heatProb_isProbability hh x
  rw [evolve_density_eq hμ hg hmg,← heatProb_integral hh x g]
  exact (integral_mono (heatProb_integrable hh x hig) (integrable_const K) hbound).trans_eq (by simp)

theorem heat_power_L1_zeroLag {μ : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hgn : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hig : Integrable g)
    {α : ℝ} (hα : 1 ≤ α) (hpow : Integrable (fun y => (g y)^α)) :
    Tendsto (fun n => ∫ x, |(HeatStart.evolve μ (zeroLag n) x)^α-(g x)^α|) atTop (𝓝 0) := by
  let cut (m : ℕ) (x : ℝ) := min (g x) (m+1:ℝ)
  have hcutn (m : ℕ) (x : ℝ) : 0 ≤ cut m x := le_min (hgn x) (by positivity)
  have hcutm (m : ℕ) : Measurable (cut m) := hmg.min measurable_const
  have hcuti (m : ℕ) : Integrable (cut m) := by
    apply hig.mono' (hcutm m).aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hcutn m x)]; exact min_le_left _ _
  let ν (m : ℕ) := densityState (cut m) (hcuti m) (hcutn m)
  have hcutp (m : ℕ) : Integrable (fun x => (cut m x)^α) :=
    (Grid.power_profile_integrable hα (by positivity : 0 ≤ (m+1:ℝ))
      (hcuti m) (hcutm m) (fun x => ⟨hcutn m x,min_le_right _ _⟩)).1
  have hconv : Tendsto (fun m => ∫ x, (cut m x)^α) atTop (𝓝 (∫ x, (g x)^α)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (g x)^α)
      (fun m => (hcutp m).aestronglyMeasurable) hpow
    · intro m
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hcutn m x) _)]
        exact Real.rpow_le_rpow (hcutn m x) (min_le_left _ _) (zero_le_one.trans hα)
    · filter_upwards with x
      have he : ∀ᶠ m : ℕ in atTop, g x ≤ (m+1:ℝ) := by
        obtain ⟨N,hN⟩ := exists_nat_ge (g x)
        filter_upwards [eventually_ge_atTop N] with n hn
        exact hN.trans (by exact_mod_cast (Nat.le_trans hn (Nat.le_succ n)))
      exact tendsto_const_nhds.congr' (he.mono fun m hm => by
        change (g x)^α = (min (g x) (m+1:ℝ))^α
        rw [min_eq_left hm])
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := ((Metric.tendsto_nhds.mp hconv) (ε/4) (by positivity)).exists
  rw [Real.dist_eq] at hm
  have htail : (∫ x, (g x)^α) - (∫ x, (cut m x)^α) < ε/4 := by
    have hh := (abs_lt.mp hm).1
    linarith
  let C (n : ℕ) (x : ℝ) := HeatStart.evolve (ν m) (zeroLag n) x
  let A (n : ℕ) (x : ℝ) := HeatStart.evolve μ (zeroLag n) x
  have hCi (n : ℕ) : Integrable (C n) := HeatStart.integrable _ (zeroLag_pos n)
  have hCb (n : ℕ) (x : ℝ) : C n x ∈ Icc 0 (m+1:ℝ) :=
    ⟨HeatStart.nonneg _ _ _,heat_density_const_bound (μ:=ν m) (g:=cut m) rfl (hcutn m)
      (hcutm m) (hcuti m) (zeroLag_pos n) (fun x => min_le_right _ _) x⟩
  have hCL1 := evolve_density_L1_zeroLag (μ:=ν m) (g:=cut m) rfl (hcutn m) (hcutm m) (hcuti m)
  have hCP := power_L1_tendsto hα (by positivity : 0 ≤ (m+1:ℝ)) hCi (hcuti m)
    hCb (fun x => ⟨hcutn m x,min_le_right _ _⟩) hCL1
  filter_upwards [(Metric.tendsto_nhds.mp hCP) (ε/4) (by positivity)] with n hn
  let a (x : ℝ) := (A n x)^α
  let c (x : ℝ) := (C n x)^α
  let b (x : ℝ) := (g x)^α
  let d (x : ℝ) := (cut m x)^α
  have ha := heat_power_contraction hμ hgn hmg hig hα (zeroLag_pos n) hpow
  have hc := heat_power_contraction (μ:=ν m) (g:=cut m) rfl (hcutn m) (hcutm m) (hcuti m) hα (zeroLag_pos n) (hcutp m)
  have hca (x : ℝ) : c x ≤ a x := Real.rpow_le_rpow (HeatStart.nonneg _ _ _)
    (heat_density_mono hμ (ν:=ν m) (f:=cut m) rfl hgn (hcutn m) hmg (hcutm m) hig (hcuti m)
      (fun x => min_le_left _ _) (zeroLag_pos n) x) (zero_le_one.trans hα)
  have hdb (x : ℝ) : d x ≤ b x := Real.rpow_le_rpow (hcutn m x) (min_le_left _ _) (zero_le_one.trans hα)
  have hi1 : Integrable (fun x => a x-c x) := ha.1.sub hc.1
  have hi2 : Integrable (fun x => |c x-d x|) := (hc.1.sub (hcutp m)).abs
  have hi3 : Integrable (fun x => b x-d x) := hpow.sub (hcutp m)
  have htriangle : (∫ x, |a x-b x|) ≤
      (∫ x, a x-c x)+(∫ x, |c x-d x|)+(∫ x, b x-d x) := by
    refine (integral_mono ((ha.1.sub hpow).abs) ((hi1.add hi2).add hi3) (fun x => ?_)).trans_eq ?_
    · change |a x-b x| ≤ (a x-c x)+|c x-d x|+(b x-d x)
      calc
        _ ≤ |a x-c x|+|c x-b x| := abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr (hca x))]; linarith [abs_sub_le (c x) (d x) (b x),abs_of_nonpos (sub_nonpos.mpr (hdb x))]
    · exact (integral_add (hi1.add hi2) hi3).trans (congrArg (fun z => z + ∫ x, b x-d x) (integral_add hi1 hi2))
  have hdiff : |(∫ x,c x)-(∫ x,d x)| ≤ ∫ x, |c x-d x| := by
    rw [← integral_sub hc.1 (hcutp m)]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun x => c x-d x)
  rw [integral_sub ha.1 hc.1,integral_sub hpow (hcutp m)] at htriangle
  change dist (∫ x, |c x-d x|) 0 < ε/4 at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn
  change dist (∫ x, |a x-b x|) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have ha' : (∫ x, a x) ≤ ∫ x,b x := ha.2
  have hbound : -(∫ x, |c x-d x|) ≤ (∫ x,c x)-(∫ x,d x) := (abs_le.mp hdiff).1
  change (∫ x,b x)-(∫ x,d x) < ε/4 at htail
  linarith

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.heat_density_mono
#print axioms G04.Dual.Smooth.heat_density_const_bound
#print axioms G04.Dual.Smooth.heat_power_L1_zeroLag
