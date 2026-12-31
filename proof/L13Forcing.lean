import L13Duhamel
import L13Common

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

lemma inject_ae (μ : FiniteMeasure ℝ) (r : Time) (k : ℕ) (s : ℝ) :
    ⇑(injection hD μ r k s) =ᵐ[volume]
      fun x => rate k s r.untopA * early hD (s,x) r μ := by
  by_cases hr : r < (s.toNNReal : Time)
  · rw [injection,ite_eq_left hr]
    filter_upwards [Lp.coeFn_smul (rate k s r.untopA) (vector hD μ (s-r.untopA)),
      vector_ae hD μ (sub_pos.mpr (Impulse.lag_pos hr))] with y hy hz
    rw [hy,Pi.smul_apply,hz,early_eval,ite_eq_left hr,smul_eq_mul]
  rw [injection,ite_eq_right hr]
  filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy
  rw [hy,early_eval,ite_eq_right hr,mul_zero]
  rfl

theorem forcing_ae (I : Inserts F n) (ω : Ω) (k : ℕ) (s : ℝ) :
    ⇑(forcing hD I ω k s) =ᵐ[volume] fun x => pulse hD k I ω (s,x) := by
  unfold forcing
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => inject_ae hD (I.mass i ω) (I.time i ω) k s] with y hy
  exact Finset.sum_congr rfl fun i _ => hy i

lemma pulse_meas (I : Inserts F n) (ω : Ω) (k : ℕ) : Measurable (pulse hD k I ω) := by
  unfold pulse Impulse.weighted
  apply Finset.measurable_fun_sum
  intro i _
  refine Measurable.mul ?_ (early_meas hD _ _)
  exact (rate_meas _ _).comp measurable_fst

lemma forcing_meas (I : Inserts F n) (ω : Ω) (k : ℕ) : Measurable (forcing hD I ω k) :=
  Spatial.from_rows (g:=fun s x => pulse hD k I ω (s,x))
    (pulse_meas hD I ω k) (forcing_ae hD I ω k)

lemma row_sq {v : ℝ → H} {a : ℝ × ℝ → ℝ} (hm : Measurable a)
    (hv : Measurable v) (he : ∀ s, ⇑(v s) =ᵐ[volume] fun x => a (s,x)) (T : ℝ≥0) :
    eLpNorm v 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))) ^ 2 =
      eLpNorm a 2 (Clock.spaceTime T) ^ 2 := by
  rw [lp_sq hv.aestronglyMeasurable,lp_sq hm.aestronglyMeasurable,Clock.spaceTime,
    lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
  apply lintegral_congr
  intro s
  rw [Lp.eNorm_def,lp_sq (Lp.aestronglyMeasurable _)]
  exact lintegral_congr_ae ((he s).mono fun x hx => by dsimp only; rw [hx])

theorem forcing_mem (T : ℝ≥0) (I : Inserts F n) (ω : Ω) (k : ℕ) :
    MemLp (forcing hD I ω k) 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))) := by
  have he := row_sq (pulse_meas hD I ω k) (forcing_meas hD I ω k) (forcing_ae hD I ω k) T
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (forcing_meas hD I ω k).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  rw [← lp_sq (forcing_meas hD I ω k).aestronglyMeasurable,he]
  exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (pulse_square hD T k I ω).eLpNorm_lt_top.ne)

theorem forcing_order (hE : ValidDomain E) (h : spatialDomain D ⊆ spatialDomain E)
    (ho : OrderedImpulses P T I J) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      0 ≤ forcing hD I ω k s ∧ forcing hD I ω k s ≤ forcing hE J ω k s := by
  filter_upwards [pulse_order hD hE h ho] with ω hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he : ∀ᵐ y ∂volume,
      0 ≤ forcing hD I ω k s y ∧ forcing hD I ω k s y ≤ forcing hE J ω k s y := by
    filter_upwards [forcing_ae hD I ω k s,forcing_ae hE J ω k s] with y hy hz
    rw [hy,hz]
    exact (hw k (s,y) (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1
  exact ⟨(Lp.coeFn_nonneg _).mp (he.mono fun _ he => he.1),
    (Lp.coeFn_le _ _).mp (he.mono fun _ he => he.2)⟩

theorem duhamel_exact (I : Inserts F n) (ω : Ω) (t : ℝ≥0) :
    ∀ᶠ k in atTop, Spatial.source (domProof D hD) 0 t (forcing hD I ω k) =
      ∑ i, emitted hD (I.mass i ω) (I.time i ω) t := by
  have hi : ∀ᶠ k in atTop, ∀ i,
      frac k t (I.time i ω).untopA • emitted hD (I.mass i ω) (I.time i ω) t =
      emitted hD (I.mass i ω) (I.time i ω) t := by
    apply eventually_all.mpr
    intro i
    by_cases h : I.time i ω < (t : Time)
    · have h' : I.time i ω < ((t:ℝ).toNNReal : Time) := by rwa [Real.toNNReal_coe]
      filter_upwards [Impulse.frac_one (Impulse.lag_pos h')] with k hk
      rw [hk,one_smul]
    exact Eventually.of_forall fun _ => by simp only [emitted,ite_eq_right h,smul_zero]
  filter_upwards [hi] with k hk
  rw [duhamel]
  exact Finset.sum_congr rfl fun i _ => hk i

end OrderChain.Spread
#check OrderChain.Spread.forcing_order
#check OrderChain.Spread.duhamel_exact
#print axioms OrderChain.Spread.forcing_order
#print axioms OrderChain.Spread.forcing_mem
#print axioms OrderChain.Spread.duhamel_exact
