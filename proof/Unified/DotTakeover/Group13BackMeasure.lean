import Unified.DotTakeover.Group13AbsorbingUnit
import Unified.Theory15.MixedMassSuperActual
import Unified.Local17.PinShort08

/- Nonzero cut and arbitrary finite initial measure, including atoms.
   The cap is on the actual coefficient, not on the dominating power. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

theorem cs (ν : Measure ℝ) {k q f : ℝ → ℝ≥0∞}
    (hk : Measurable k) (hq : Measurable q) (hf : Measurable f)
    (hp : ∀ z, f z ≠ 0) (ht : ∀ z, f z ≠ ∞) :
    (∫⁻ z, k z*q z ∂ν)^2 ≤
      (∫⁻ z, f z*q z ∂ν) * ∫⁻ z, (k z)^2 * (q z / f z) ∂ν := by
  have h₁ : Measurable (fun z => (f z*q z)^(1/(2:ℝ))) := (hf.mul hq).pow_const _
  have h₂ : Measurable (fun z => (k z ^ 2 * (q z / f z))^(1/(2:ℝ))) :=
    ((hk.pow_const (2:ℕ)).mul (hq.div hf)).pow_const _
  have he (z : ℝ) :
      (f z*q z)^(1/(2:ℝ)) * (k z ^ 2 * (q z / f z))^(1/(2:ℝ)) = k z*q z := by
    have hm : f z*q z*(k z ^ 2 * (q z / f z)) = (k z*q z)^2 := by
      rw [mul_pow,show f z*q z*(k z ^ 2 * (q z / f z)) =
        k z^2 * (q z * (f z * (q z / f z))) by ac_rfl,
        ENNReal.mul_div_cancel (hp z) (ht z),sq (q z)]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hm,← ENNReal.rpow_two,
      ← ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    h₁.aemeasurable h₂.aemeasurable
  simp only [Pi.mul_apply,he,← ENNReal.rpow_mul,show (1:ℝ)/2*2=1 by norm_num,
    ENNReal.rpow_one] at h
  have hd := pow_le_pow_left₀ (by simp) h 2
  simp only [mul_pow,← ENNReal.rpow_mul_natCast,Nat.cast_ofNat,
    show (1:ℝ)/2*2=1 by norm_num,ENNReal.rpow_one] at hd
  exact hd


def initial (r : ℝ≥0) (x : ℝ) (μ : FiniteMeasure ℝ) (p : ℝ × ℝ) :=
  ∫⁻ z, ENNReal.ofReal (bridge x r z p) ∂μ.toMeasure

theorem joint (r : ℝ≥0) (x : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (bridge x r q.2 q.1)) := by
  have hm := Unified.Local20.measurable_heat
  exact ((hm.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ =>
    (1-p.1.1,x-p.1.2)) by fun_prop)).mul (hm.comp (show Measurable
      (fun p : (ℝ × ℝ) × ℝ => (p.1.1-(r:ℝ),p.1.2-p.2)) by fun_prop))).ennreal_ofReal

theorem initial_meas (r : ℝ≥0) (x : ℝ) (μ : FiniteMeasure ℝ) :
    Measurable (initial r x μ) := (joint r x).lintegral_prod_right'

theorem heat_value (μ : FiniteMeasure ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ENNReal.ofReal (HeatStart.evolve μ s x) =
      ∫⁻ z, ENNReal.ofReal (heatKernel s (x-z)) ∂μ.toMeasure :=
  ofReal_integral_eq_lintegral_ofReal (HeatStart.slice_integrable μ hs x)
    (ae_of_all _ fun _ => heatKernel_nonneg _ _)

theorem initial_eq (r : ℝ≥0) (x : ℝ) (μ : FiniteMeasure ℝ) (p : ℝ × ℝ) (hp : (r:ℝ) < p.1) :
    initial r x μ p = W x p * ENNReal.ofReal (HeatStart.evolve μ (p.1-r) p.2) := by
  rw [heat_value μ (sub_pos.mpr hp),W,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ => ENNReal.ofReal_mul (heatKernel_nonneg _ _)

theorem initial_energy {r : ℝ≥0} (hr : r < 1) (x : ℝ) (μ : FiniteMeasure ℝ) :
    (∫⁻ p, initial r x μ p ^ 2) ≤ bridgeCost *
      ENNReal.ofReal (HeatStart.evolve μ (1-(r:ℝ)) x)^2 := by
  have hr₁ : (r:ℝ) < 1 := by exact_mod_cast hr
  have ht := sub_pos.mpr hr₁
  rw [heat_value μ ht]
  let f := fun z => ENNReal.ofReal (heatKernel (1-(r:ℝ)) (x-z))
  let k := fun (p : ℝ × ℝ) (z : ℝ) => ENNReal.ofReal (bridge x r z p)
  let q := fun _ : ℝ => (1 : ℝ≥0∞)
  have hk : Measurable (Function.uncurry k) := joint r x
  have hf : Measurable f := by
    unfold f heatKernel
    simp only [ite_eq_left ht]
    fun_prop
  have hq : Measurable q := measurable_const
  have hp : ∀ z, f z ≠ 0 := fun _ => (ENNReal.ofReal_pos.mpr (heatKernel_pos ht _)).ne'
  have ht' : ∀ z, f z ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
  let mass := ∫⁻ z, f z * q z ∂μ.toMeasure
  have he : (∫⁻ p, initial r x μ p ^ 2) ≤
      ∫⁻ p, mass * (∫⁻ z, k p z ^ 2 * (q z / f z) ∂μ.toMeasure) := by
    apply lintegral_mono
    intro p
    have hpk : Measurable (k p) := hk.comp (measurable_const.prodMk measurable_id)
    have hh := cs μ.toMeasure hpk hq hf hp ht'
    have heq : (∫⁻ z, k p z * q z ∂μ.toMeasure) = initial r x μ p := by
      simp only [q,mul_one]; rfl
    rw [heq] at hh
    exact hh
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => k p.1 p.2 ^ 2 * (q p.2 / f p.2)) :=
    (hk.pow_const (2:ℕ)).mul ((hq.div hf).comp measurable_snd)
  apply he.trans
  rw [lintegral_const_mul _ hm.lintegral_prod_right',lintegral_lintegral_swap hm.aemeasurable]
  have hs : (∫⁻ z, (∫⁻ p, k p z ^ 2 * (q z / f z)) ∂μ.toMeasure) ≤ bridgeCost * mass := by
    rw [show mass = ∫⁻ z, f z * q z ∂μ.toMeasure from rfl,
      ← lintegral_const_mul' _ _ bridgeCost_finite]
    apply lintegral_mono
    intro z
    have hmz : Measurable (fun p => k p z ^ 2) :=
      (hk.comp (measurable_id.prodMk measurable_const)).pow_const (2:ℕ)
    have hz : (∫⁻ p, k p z ^ 2) ≤ f z ^ 2 * bridgeCost := by
      have h := bridge_energy x r.coe_nonneg hr₁.le z
      have hn (p : ℝ × ℝ) : 0 ≤ bridge x r z p :=
        mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
      simp_rw [ENNReal.ofReal_pow (hn _),ENNReal.ofReal_pow (heatKernel_nonneg _ _)] at h
      exact h
    change (∫⁻ p, k p z ^ 2 * (q z / f z)) ≤ bridgeCost * (f z * q z)
    rw [lintegral_mul_const _ hmz]
    refine (mul_le_mul_left hz _).trans_eq ?_
    rw [mul_comm _ bridgeCost,mul_assoc,sq,mul_assoc,
      ENNReal.mul_div_cancel (hp z) (ht' z)]
  refine (mul_le_mul_right hs mass).trans_eq ?_
  simp only [mass,q,mul_one,f,sq]
  ac_rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

def after (r : ℝ≥0) (b : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => if r < t then b t w y else 0

theorem after_pred (hb : Paths.PredictableField F.predictable b) (r : ℝ≥0) :
    Paths.PredictableField F.predictable (after r b) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (show Measurable (fun p : (ℝ≥0 × Ω) × ℝ => b p.1.1 p.1.2 p.2) from hb) measurable_const

def start (X : Paths.Process Ω) (x : ℝ) (r : ℝ≥0) (w : Ω) :=
  HeatStart.evolve (X r w) (1-(r:ℝ)) x

def datum (X : Paths.Process Ω) (x a γ : ℝ) (r : ℝ≥0) (w : Ω) :=
  ENNReal.ofReal (start X x r w ^ (a*γ))

def fieldFinite (P : Measure Ω) (a : ℝ) (b : Paths.Field Ω) :=
  ∀ᵐ w ∂P, (∫⁻ p, Clock.power b (a*1) w p ∂Clock.spaceTime 1) ≠ ∞

theorem after_fieldFinite (h : fieldFinite P a b) (ha : 0 < a) (r : ℝ≥0) :
    fieldFinite P a (after r b) := by
  unfold fieldFinite at h ⊢
  filter_upwards [h] with w hw
  refine ne_top_of_le_ne_top hw (lintegral_mono fun p => ?_)
  unfold Clock.power
  refine ENNReal.rpow_le_rpow ?_ (mul_nonneg ha.le zero_le_one)
  simp only [after]
  split <;> simp

def Restart (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω) (r : ℝ≥0)
    (M : ℝ≥0 → Ω → Conv.Space) :=
  ∀ᵐ w ∂P, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (r:ℝ) < p.1 → p.1 < 1 →
    (u p.1.toNNReal w p.2 : ℝ) = HeatStart.evolve (X r w) (p.1-r) p.2 + (M 1 w) p

variable {M Y : ℝ≥0 → Ω → Conv.Space}

theorem cap_bound [IsProbabilityMeasure P] (hu : Paths.PredictableField F.predictable u)
    (hb : Paths.PredictableField F.predictable b)
    (ha : 1 < a) (ha' : a ≤ 2) (hj : 1 ≤ a*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hle : ∀ s w y, (b s w y : ℝ) ≤ (u s w y : ℝ)^γ)
    (hr : r < 1) (hm : Restart P X u r M) (n : ℕ)
    (hz : ∀ᵐ w ∂P, ∀ s ≤ r, Y s w = 0)
    (he : ∀ᵐ w ∂P, ∀ᵐ p ∂volume,
      p.1 ∈ Ioc (0:ℝ) (capTime a 1 x (after r b) n w : ℝ) →
      heatKernel (1-p.1) (x-p.2) * (M 1 w) p = (Y 1 w) p) :
    ∀ᵐ w ∂P, budget a 0 (pole 1 x 1 (after r b)) n w ≤ obsCost a (a*γ) *
      (maximum r 1 Y w ^ (a*γ) + datum X x a γ r w) := by
  have ha₀ := zero_lt_one.trans ha
  unfold Restart at hm
  filter_upwards [hm,he,maximum_eq hz 1] with w h₁ h₂ h₃
  let τ := capTime a 1 x (after r b) n w
  have hτ : τ < 1 := (cap_le ..).trans_lt (cutoff_strict n)
  have hτ' : (τ:ℝ) < 1 := by exact_mod_cast hτ
  let U := fun p : ℝ × ℝ => (after r u p.1.toNNReal w p.2 : ℝ≥0∞)
  have hmU : Measurable U := by
    have heq : Clock.power (after r u) 1 w = U := by
      funext p
      simp only [Clock.power,U,ENNReal.rpow_one]
    rw [← heq]
    exact Clock.measurable_power (after_pred hu r) 1 w
  have hl : Clock.spaceTime τ ≤ volume := by
    rw [Conv.spaceTime_eq]
    exact Measure.restrict_le_self
  have ht : ∀ᵐ p ∂Clock.spaceTime τ, p.1 ∈ Ioc (0:ℝ) (τ:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hd : ∀ᵐ p ∂Clock.spaceTime τ, W x p * U p ≤ initial r x (X r w) p + ‖(Y 1 w) p‖ₑ := by
    filter_upwards [ht,ae_mono hl h₁,ae_mono hl h₂] with p hp hv heq
    by_cases h : (r:ℝ) < p.1
    · have h' : r < p.1.toNNReal := lt_of_not_ge fun e => h.not_ge (Real.toNNReal_le_iff_le_coe.mp e)
      rw [initial_eq r x _ p h]
      simp only [U,after,ite_eq_left h']
      rw [W,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
        ← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
        ← ENNReal.ofReal_add (mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg _ _ _))
          (abs_nonneg _),hv h (hp.2.trans_lt hτ'),mul_add,heq hp]
      exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_abs_self _))
    · have hh : ¬ r < p.1.toNNReal :=
        (Real.toNNReal_le_iff_le_coe.mpr (le_of_not_gt h)).not_gt
      simp [U,after,hh]
  have hE := observed_L2 (fun p => W x p * U p) (initial r x (X r w)) (Y 1 w) τ
    (initial_meas ..) hd
  have h₄ := hE.trans (mul_le_mul_right (add_le_add (initial_energy hr x (X r w)) le_rfl) _)
  have h₅ := unit_holder ha' hj (mul_lt_of_lt_one_right ha₀ hg') τ hτ.le x U hmU h₄
  have h₆ : ‖Y 1 w‖ₑ ≤ maximum r 1 Y w := by
    rw [h₃]
    exact le_iSup₂_of_le 1 le_rfl le_rfl
  rw [budget_eq ha₀,clock_pole (after_pred hb r) ha₀.le zero_le_one,
    datum,← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ start X x r w from
      HeatStart.nonneg _ _ _) (zero_le_one.trans hj)]
  refine le_trans ?_ (h₅.trans (mul_le_mul_right
    (add_le_add (ENNReal.rpow_le_rpow h₆ (zero_le_one.trans hj)) le_rfl) _))
  apply lintegral_mono
  intro p
  apply mul_le_mul_right
  have hle' : (after r b p.1.toNNReal w p.2 : ℝ) ≤
      (after r u p.1.toNNReal w p.2 : ℝ)^γ := by
    unfold after
    split
    · exact hle _ _ _
    · simpa only [NNReal.coe_zero] using Real.rpow_nonneg (show (0:ℝ) ≤ 0 from le_rfl) γ
  have hh := ENNReal.ofReal_le_ofReal hle'
  rw [ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg,ENNReal.ofReal_coe_nnreal] at hh
  change (after r b p.1.toNNReal w p.2 : ℝ≥0∞) ^ (a * 1) ≤ U p ^ (a*γ)
  rw [mul_one,mul_comm a γ,ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow hh ha₀.le

end Group13.Back
#check Group13.Back.cap_bound
#print axioms Group13.Back.initial_energy
#print axioms Group13.Back.cap_bound
