import Unified.Local16.UniformClockRootBounds
import Unified.BridgeDomain
import Unified.MildIdentities
import Unified.TailWhite
import Unified.TailJump
import Unified.Local16.True
import SHEClosed.Conditional.Jumps
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {M : ℝ≥0 → Ω → ℝ}

/- Read the clock and the actual density on the physical strip with either
   endpoint convention. No separated copy of the driving noise is used. -/
abbrev strip := Local16.ClockRoot.strip
abbrev value (u : Paths.Field Ω) := Local16.ClockRoot.read u
abbrev clock (a : ℝ) (b : Paths.Field Ω) := Local16.ClockRoot.accrued a b
def root (a : ℝ) (b : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  clock a b ω T ^ (1 / a : ℝ)
def RootMoment (P : Measure Ω) (a : ℝ) (b : Paths.Field Ω) :=
  ∀ T, (∫⁻ ω, root a b T ω ∂P) < ∞

theorem window (T : ℝ≥0) :
    Clock.spaceTime T = (volume : Measure (ℝ × ℝ)).restrict (strip T) :=
  Local16.ClockRoot.strip_eq T

theorem strip_meas (T : ℝ≥0) : MeasurableSet (strip T) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem cut_window {t : ℝ≥0} (ht : t ≤ T) :
    (Clock.spaceTime T).restrict (strip t) = Clock.spaceTime t := by
  rw [window,window,Measure.restrict_restrict (strip_meas t),
    inter_eq_self_of_subset_left (show strip t ⊆ strip T from
      fun _ h => ⟨⟨h.1.1,h.1.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩,trivial⟩)]

theorem value_meas (hp : Paths.PredictableField F.predictable u) :
    Measurable (Function.uncurry (value u)) := Local16.ClockRoot.read_meas hp

def mass (X : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) : ℝ := (X t ω).mass

theorem mass_adapted (ad : Adapted F X) : StronglyAdapted F (mass X) := by
  intro t
  have h := ((Measure.measurable_coe (α := ℝ) MeasurableSet.univ).comp (ad t).subtypeVal).ennreal_toReal
  exact h.stronglyMeasurable

theorem mass_true (ad : Adapted F X) (hm : Martingale M F P)
    (eq : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass : ℝ) + M t ω) :
    Martingale (mass X) F P :=
  ((martingale_const F P (μ.mass : ℝ)).add hm).congr (mass_adapted ad)
    (fun t => eq.mono fun _ h => (h t).symm)

/-- The positive mass is bounded in expectation even before we have any
integrable envelope for the unstopped stochastic integral. -/
theorem mass_fatou (eq : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass : ℝ) + M t ω)
    (T : ℝ≥0) (σ : ℕ → Ω → ℝ≥0) (Z : ℕ → ℝ≥0 → Ω → ℝ)
    (hm : ∀ n, Martingale (Z n) F P) (hz : ∀ n, Z n 0 =ᵐ[P] 0)
    (hs : ∀ n, ∀ ω, Z n T ω = M (σ n ω) ω)
    (ht : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, σ n ω = T) :
    (∫⁻ ω, (X T ω : Measure ℝ) univ ∂P) ≤ μ.mass := by
  let L (n : ℕ) (ω : Ω) := (μ.mass : ℝ) + Z n T ω
  have h (n) : Martingale (fun t ω => (μ.mass : ℝ) + Z n t ω) F P :=
    (martingale_const F P (μ.mass : ℝ)).add (hm n)
  have he (n) : ∀ᵐ ω ∂P, L n ω = mass X (σ n ω) ω := by
    filter_upwards [eq] with ω hw
    simp only [L, hw, hs]
  have hb (n) : (∫⁻ ω, ENNReal.ofReal (L n ω) ∂P) ≤ μ.mass := by
    have hn : ∀ᵐ ω ∂P, 0 ≤ L n ω := (he n).mono fun _ e => e.ge.trans' (NNReal.coe_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable (L n) P from (h n).integrable T) hn]
    have hv := (hm n).setIntegral_eq (show 0 ≤ T from bot_le) (s:=univ) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ,integral_congr_ae (hz n)] at hv
    simp only [Pi.zero_apply,integral_zero] at hv
    simp [L,integral_add (integrable_const (μ.mass : ℝ)) ((hm n).integrable T),← hv]
  have hm' (n) : Measurable (fun ω => ENNReal.ofReal (L n ω)) :=
    (((h n).1 T).measurable.mono (F.le T) le_rfl).ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le (μ:=P) (u:=atTop) hm').trans
    (liminf_le_of_frequently_le (Eventually.of_forall hb).frequently))
  apply lintegral_mono_ae
  filter_upwards [ht,ae_all_iff.mpr he] with ω hw hw'
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hw] with n hn
  simp only [hw' n,hn,mass,ENNReal.ofReal_coe_nnreal,FiniteMeasure.ennreal_mass,le_refl]

theorem current (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hl : Paths.RepresentsLeft P X u) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ ω ∂P,
      (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω) := by
  have hj := SHEClosed.Conditional.jump_null P X (fun t => (ad t).mono (F.le _) le_rfl) hc
  have hp : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) = Paths.densityMeasure (u p.2.toNNReal p.1) := by
    filter_upwards [hl,hj] with p he hd
    exact (congrArg FiniteMeasure.toMeasure hd.symm).trans he
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

theorem mass_budget (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hl : Paths.RepresentsLeft P X u) (hu : Paths.PredictableField F.predictable u)
    (bound : ∀ t, (∫⁻ ω, (X t ω : Measure ℝ) univ ∂P) ≤ μ.mass)
    (T : ℝ≥0) : Local16.ClockRoot.MassBudget P T μ u := by
  let B := μ.mass
  have hB : μ.mass ≤ B := le_rfl
  have hu' : Measurable (fun z : (Ω × ℝ) × ℝ => value u z.1.1 (z.1.2,z.2)) :=
    (value_meas hu).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hm : Measurable (Function.uncurry (fun ω (s : ℝ) => ∫⁻ y, value u ω (s,y))) :=
    hu'.lintegral_prod_right'
  have eq (ω) : (∫⁻ z, value u ω z ∂Clock.spaceTime T) =
      ∫⁻ s in Ioc (0:ℝ) T, ∫⁻ y, value u ω (s,y) :=
    lintegral_prod _ ((value_meas hu).comp (measurable_prodMk_left (x:=ω))).aemeasurable
  rw [Local16.ClockRoot.MassBudget, ← FiniteMeasure.ennreal_mass, mul_comm]
  change (∫⁻ ω, ∫⁻ z, value u ω z ∂Clock.spaceTime T ∂P) ≤ (B:ℝ≥0∞) * T
  simp_rw [eq]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine le_trans (b := ∫⁻ _s in Ioc (0:ℝ) T, (B:ℝ≥0∞)) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (current ad hc hl)] with s hs
    refine le_trans ?_ ((bound s.toNNReal).trans (ENNReal.coe_le_coe.mpr hB))
    apply lintegral_mono_ae
    filter_upwards [hs] with ω hw
    rw [hw,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact le_rfl
  · simp [Real.volume_Ioc]

/-- Preserve time zero in the cutoff, permitting a literal pathwise
identity of the primitive even on an exceptional Poisson sample. -/
def clip (τ : Ω → ℝ≥0) (b : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω y => if t ≤ τ ω then b t ω y else 0

theorem clip_pred {τ : Ω → ℝ≥0}
    (st : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hb : Paths.PredictableField F.predictable b) :
    Paths.PredictableField F.predictable (clip τ b) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hs : MeasurableSet {z : ℝ≥0 × Ω | z.1 ≤ τ z.2} := by
    have h0 : MeasurableSet {z : ℝ≥0 × Ω | z.1 = 0} :=
      (Picard.predictable_time (F:=F)) (measurableSet_singleton 0)
    convert h0.union (predictable_stochasticInterval st) using 1
    ext p
    simp only [mem_ofPred_eq,mem_union,WithTop.coe_le_coe]
    rcases eq_or_lt_of_le (show 0 ≤ p.1 from bot_le) with hp|hp
    · simp [← hp]
    · simp [hp,hp.ne']
  exact Measurable.ite (measurable_fst hs) hb measurable_const

omit m in
theorem clip_clock (τ : Ω → ℝ≥0) (b : Paths.Field Ω) (ha : 0 < a)
    (ω : Ω) (T : ℝ≥0) : clock a (clip τ b) ω T = clock a b ω (min T (τ ω)) := by
  rw [clock,clock,Local16.ClockRoot.accrued,Local16.ClockRoot.accrued,← cut_window (min_le_left T (τ ω)),← lintegral_indicator (strip_meas _)]
  apply lintegral_congr_ae
  rw [window]
  have hnull : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ (τ ω : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ (τ ω:ℝ) from by simp [ae_iff])
  filter_upwards [ae_restrict_of_ae hnull,ae_restrict_mem (strip_meas T)] with p hp h
  have he := Real.toNNReal_le_iff_le_coe (r:=p.1) (p:=τ ω)
  by_cases hlt : p.1 < (τ ω:ℝ)
  · have hm : p ∈ strip (min T (τ ω)) :=
      ⟨⟨h.1.1,by rw [NNReal.coe_min]; exact lt_min h.1.2 hlt⟩,trivial⟩
    simp only [indicator_of_mem hm, Clock.power, clip, ite_eq_left (he.mpr hlt.le)]
  · have hm : p ∉ strip (min T (τ ω)) := fun h' =>
      hlt (h'.1.2.trans_le (NNReal.coe_le_coe.mpr (min_le_right ..)))
    have hn : ¬ p.1.toNNReal ≤ τ ω := fun ht => hlt ((he.mp ht).lt_of_ne hp)
    simp [indicator_of_notMem hm,Clock.power,clip,hn,ENNReal.zero_rpow_of_pos ha]

omit [IsProbabilityMeasure P] in
theorem root_bound {E : Type*} [NormedAddCommGroup E] {R : ℝ≥0∞}
    (hp : Paths.PredictableField F.predictable b) (ha : 0 < a)
    (hR : R ≠ ∞) {K : ℝ≥0 → Ω → ℝ → E}
    (hK : ∀ s ω y, ‖K s ω y‖ₑ ≤ R * (b s ω y : ℝ≥0∞))
    (ω : Ω) (T : ℝ≥0) :
    (Tail.clock a 0 T K ω) ^ (1/a:ℝ) ≤ R * root a b T ω := by
  have hf := (ENNReal.rpow_lt_top_of_nonneg ha.le hR).ne
  have h : Tail.clock a 0 T K ω ≤ R ^ a * clock a b ω T := by
    rw [clock,Local16.ClockRoot.accrued,Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hp a ω).aemeasurable,
      ← lintegral_const_mul' _ _ hf]
    refine lintegral_mono fun s => ?_
    dsimp only
    rw [← lintegral_const_mul' _ _ hf]
    exact lintegral_mono fun y => (ENNReal.rpow_le_rpow (hK _ _ _) ha.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ ha.le)
  refine (ENNReal.rpow_le_rpow h (one_div_nonneg.mpr ha.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ha.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel ha.ne', ENNReal.rpow_one]
  rfl

theorem scalar_bound (hp : Paths.PredictableField F.predictable b)
    {B : ℝ} {f : ℝ≥0 × ℝ → ℝ} (hf : ∀ z, ‖f z‖ ≤ B)
    (ha : 0 < a) (ω : Ω) (T : ℝ≥0) :
    Tail.clock a 0 T (Gaussian.integrand 1 b f) ω ^ (1/a:ℝ) ≤
      ENNReal.ofReal B * root a b T ω := by
  apply root_bound hp ha ENNReal.ofReal_ne_top _ ω T
  intro s ξ y
  simp only [Gaussian.integrand,Real.rpow_one,← ofReal_norm,norm_mul,
    ENNReal.ofReal_mul (norm_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hf _)) _

omit [IsProbabilityMeasure P] in
theorem scalar_moment (hp : Paths.PredictableField F.predictable b)
    {B : ℝ} {f : ℝ≥0 × ℝ → ℝ} (hf : ∀ z, ‖f z‖ ≤ B)
    (ha : 0 < a) (h : (∫⁻ ω, root a b T ω ∂P) < ∞) :
    (∫⁻ ω, Tail.clock a 0 T (Gaussian.integrand 1 b f) ω ^ (1/a:ℝ) ∂P) < ∞ := by
  refine (lintegral_mono (fun ω => scalar_bound hp hf ha ω T)).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

end RegularizedBounds

