import L13Propagate

/- Actual full-line and Dirichlet impulses, with arbitrary finite
   starting measures. Singular atoms require formulas at every start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Spread
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open OrderChain.Rank (H)
open OrderChain.Analytic (nonneg monotone row_comp)
set_option maxHeartbeats 750000

variable {D E : Domain} {a b : ℝ} {μ ν : FiniteMeasure ℝ} {f : ℝ → ℝ}


open OrderChain.Impulse (width frac rate Time)
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {T : ℝ≥0} {n l : ℕ} {I : Inserts F n} {J : Inserts F l}

open OrderChain.Analytic (op domProof)
variable (hD : ValidDomain D)

def injection (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (r : Time) (k : ℕ) (s : ℝ) : H :=
  if r < (s.toNNReal : Time) then
    rate k s r.untopA • vector hD μ (s-r.untopA)
  else 0

def emitted (hD : ValidDomain D) (μ : FiniteMeasure ℝ) (r : Time) (t : ℝ≥0) : H :=
  if r < (t : Time) then vector hD μ ((t:ℝ)-r.untopA) else 0

lemma injection_step (μ : FiniteMeasure ℝ) (r : Time) (k : ℕ)
    {s : ℝ} {t : ℝ≥0} (hs : s ∈ Ioo (0:ℝ) (t:ℝ)) :
    op hD s.toNNReal t (injection hD μ r k s) =
      rate k s r.untopA • emitted hD μ r t := by
  have ht : s.toNNReal < t := by
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ hs.1.le]
    exact hs.2
  by_cases hr : r < (s.toNNReal : Time)
  · have h := hr.trans (WithTop.coe_lt_coe.mpr ht)
    rw [injection,ite_eq_left hr,map_smul,emitted,ite_eq_left h,
      propagate hD μ (sub_pos.mpr (Impulse.lag_pos hr)) ht,Real.coe_toNNReal _ hs.1.le,
      show s - (r.untopA:ℝ) + ((t:ℝ)-s) = (t:ℝ) - r.untopA by ring]
  rw [injection,ite_eq_right hr,map_zero]
  by_cases h : r < (t : Time)
  · have hz : ¬s ∈ Ioc (r.untopA:ℝ) ((r.untopA:ℝ)+width k) := by
      intro he
      have h' : (r.untopA : Time) = r := by
        rw [WithTop.untopA_eq_untop (ne_top_of_lt h),WithTop.coe_untop]
      apply hr
      rw [← h',WithTop.coe_lt_coe,← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
      exact he.1
    rw [rate,ite_eq_right hz,zero_smul]
  rw [emitted,ite_eq_right h,smul_zero]

lemma rate_meas (k : ℕ) (r : ℝ) : Measurable (fun s => rate k s r) :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_const

lemma rate_mem (k : ℕ) (r t : ℝ) :
    IntegrableOn (fun s => rate k s r) (Ioc 0 t) := by
  refine Integrable.of_bound (rate_meas k r).aestronglyMeasurable (1 / width k) ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (Impulse.rate_pos _ _ _),rate]
  split
  · exact le_rfl
  exact one_div_nonneg.mpr (Impulse.width_pos _).le

lemma rate_integral (k : ℕ) (r t : ℝ) (hr : 0 ≤ r) :
    (∫ s in Ioc 0 t, rate k s r) = frac k t r := by
  have he : (fun s => rate k s r) =
      (Ioc r (r+width k)).indicator (fun _ => 1 / width k) := by
    funext s
    simp only [rate,indicator]
  rw [he,setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,max_eq_right hr]
  simpa only [mul_one] using Impulse.pulse_formula k r t (f:=fun _ => 1) (c:=1) (fun _ _ _ => rfl)

def forcing (hD : ValidDomain D) (I : Inserts F n) (ω : Ω) (k : ℕ) (s : ℝ) : H :=
  ∑ i, injection hD (I.mass i ω) (I.time i ω) k s

theorem duhamel (I : Inserts F n) (ω : Ω) (k : ℕ) (t : ℝ≥0) :
    Spatial.source (domProof D hD) 0 t (forcing hD I ω k) =
      ∑ i, frac k t (I.time i ω).untopA • emitted hD (I.mass i ω) (I.time i ω) t := by
  let V := fun i => emitted hD (I.mass i ω) (I.time i ω) t
  let g := fun i s => rate k s (I.time i ω).untopA • V i
  have he : (fun s : ℝ => op hD s.toNNReal t (forcing hD I ω k s)) =ᵐ[
      volume.restrict (Ioc 0 (t:ℝ))] fun s => ∑ i, g i s := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [forcing,map_sum]
    exact Finset.sum_congr rfl fun i _ => injection_step hD _ _ _ hs
  have hi (i) : IntegrableOn (g i) (Ioc (0:ℝ) (t:ℝ)) :=
    (rate_mem k (I.time i ω).untopA t).smul_const (V i)
  rw [Spatial.source,Real.toNNReal_coe,integral_congr_ae he,integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_smul_const,rate_integral k _ _ (NNReal.coe_nonneg _)]

end OrderChain.Spread
#check OrderChain.Spread.duhamel
#print axioms OrderChain.Spread.injection_step
#print axioms OrderChain.Spread.duhamel
