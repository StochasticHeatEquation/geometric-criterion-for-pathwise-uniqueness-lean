import Unified.DotTakeover.WindowShort05
import Unified.Local17.ShortKernel

/-! Full-range Hölder input and finite-budget absorption, with the original
    strip and stopped amplitude. All moment estimates concern capped clocks. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.ShortInput05
open ClockRoot HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {a γ x D j : ℝ} {δ t : ℝ≥0} {L : ClockRoot.Driver P F a} {c : Scheme a}

def θ (j : ℝ) := 1-j/2
def ρ (a j : ℝ) := (a-j)/θ j
def lengthCost (p : ℝ) := ENNReal.ofReal (Local17.Short.factor p * 128)
def holderCost (a j : ℝ) : ℝ≥0∞ := lengthCost (ρ a j) ^ θ j
def heatEnergy (D x : ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) :=
  ∫⁻ p, (ENNReal.ofReal (w D x p) * read u ω p)^2 ∂Clock.spaceTime t

theorem strip_power (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128)
    (ht : t ≤ δ) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (∫⁻ z, (ENNReal.ofReal (w D x z)) ^ p ∂Clock.spaceTime t) ≤
      lengthCost p * (δ:ℝ≥0∞) := by
  unfold Clock.spaceTime
  rw [lintegral_prod _ (((w_meas D x).ennreal_ofReal.pow_const p).aemeasurable)]
  refine le_trans (b:=∫⁻ _v in Ioc (0:ℝ) (t:ℝ), lengthCost p) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have h1 : 1 ≤ D-v := by linarith [show (t:ℝ) ≤ δ from ht,hv.2]
    have h2 : D-v ≤ 128 := by linarith [hv.1]
    unfold w
    rw [Local17.Short.heat_slice hp (zero_lt_one.trans_le h1)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by unfold Local17.Short.factor; positivity)
    exact (Real.rpow_le_rpow_of_exponent_le h1 (show (1-p)/2 ≤ 1 by linarith)).trans
      (by simpa using h2)
  · rw [setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (ENNReal.coe_le_coe.mpr ht) _

private theorem pointwise (ha : 1 ≤ a) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hj : a*γ < 2) (c : Scheme a) (u : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ)
    (x D : ℝ) :
    cost a D x (amplitude c γ u) ω z ≤
      ((ENNReal.ofReal (w D x z) * read u ω z)^2)^(a*γ/2) *
        (ENNReal.ofReal (w D x z)^(ρ a (a*γ)))^(θ (a*γ)) := by
  have ha0 := zero_lt_one.trans_le ha
  have hj0 := mul_nonneg ha0.le hg
  have hj' : 0 < θ (a*γ) := by unfold θ; linarith
  have hu : 0 ≤ (u z.1.toNNReal ω z.2 : ℝ) := NNReal.coe_nonneg _
  have hw : 0 ≤ w D x z := heatKernel_nonneg _ _
  have hd : 0 ≤ a-a*γ := sub_nonneg.mpr (mul_le_of_le_one_right ha0.le hg'.le)
  refine (ENNReal.ofReal_le_ofReal (growth ha hg hg'.le c u ω z x D)).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hw _),← ENNReal.ofReal_rpow_of_nonneg hw ha0.le,
    ← ENNReal.ofReal_rpow_of_nonneg hu hj0,ENNReal.ofReal_coe_nnreal,← ENNReal.rpow_two,
    ← ENNReal.rpow_mul,show (2:ℝ)*(a*γ/2) = a*γ by ring,
    ENNReal.mul_rpow_of_nonneg _ _ hj0,← ENNReal.rpow_mul,ρ,div_mul_cancel₀ _ hj'.ne',
    mul_right_comm,← ENNReal.rpow_add_of_nonneg _ _ hj0 hd,show a*γ+(a-a*γ) = a by ring]
  rfl

theorem holder_strip (ha : 1 ≤ a) (hg : 0 < γ) (hg' : γ < 1)
    (hj : a*γ < 2) (hu : Paths.PredictableField F.predictable u)
    (c : Scheme a) (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128)
    (x : ℝ) (ht : t ≤ δ) (ω : Ω) :
    (∫⁻ z, cost a D x (amplitude c γ u) ω z ∂Clock.spaceTime t) ≤
      (δ:ℝ≥0∞) ^ θ (a*γ) * holderCost a (a*γ) *
        (heatEnergy D x u t ω) ^ (a*γ/2) := by
  have ha0 := zero_lt_one.trans_le ha
  have hj0 := mul_pos ha0 hg
  have hj' : 0 < θ (a*γ) := by unfold θ; linarith
  have hp := div_pos (sub_pos.mpr (mul_lt_of_lt_one_right ha0 hg')) hj'
  have hm : Measurable (fun z => read u ω z) := (read_meas hu).comp (measurable_prodMk_left (x:=ω))
  have hw := (w_meas D x).ennreal_ofReal
  refine (lintegral_mono fun z => pointwise ha hg.le hg' hj c u ω z x D).trans ?_
  have h := RootAux.product_powers (Clock.spaceTime t)
    ((hw.mul hm).pow_const (2:ℕ)) (hw.pow_const (ρ a (a*γ)))
    (half_pos hj0) hj'.le (by unfold θ; ring)
  refine h.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow
    (strip_power hD hD' ht hp x) hj'.le) _).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hj'.le]
  unfold heatEnergy holderCost ρ
  ac_rfl

/-- Preserve the short duration outside the sublinear term. -/
theorem absorb {A V d m : ℝ≥0∞} (hg : 0 ≤ γ) (hg' : γ < 1)
    (hv : V ≠ ∞) (hd : d ≤ 1) (h : V ≤ d * A * (m + V^γ)) :
    V ≤ d * (2*A + RootAux.Single.allowance (2*A) γ) * (1+m) := by
  apply ENNReal.le_of_add_le_add_left hv
  rw [← two_mul]
  have hs := RootAux.Single.sublinear (2*A) V hg hg'
  have hh : d * (2*A*V^γ) ≤ d * RootAux.Single.allowance (2*A) γ + V := by
    refine (mul_le_mul_right hs d).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left' hd)
  have hm : d * (2*A) * m + d * RootAux.Single.allowance (2*A) γ ≤
      d * (2*A + RootAux.Single.allowance (2*A) γ) * (1+m) := by
    rw [mul_add d,mul_add _ 1,mul_one,add_mul]
    exact (add_le_add (le_add_self (a:=d * (2*A) * m) (b:=d*RootAux.Single.allowance (2*A) γ*m))
      (le_add_self (a:=d * RootAux.Single.allowance (2*A) γ) (b:=d*(2*A)))).trans_eq (by ac_rfl)
  refine (mul_le_mul_right h 2).trans ?_
  rw [show 2 * (d*A*(m+V^γ)) = d*(2*A)*m + d*(2*A*V^γ) by ring]
  exact (add_le_add le_rfl hh).trans
    ((show d*(2*A)*m + (d*RootAux.Single.allowance (2*A) γ + V) =
      V + (d*(2*A)*m + d*RootAux.Single.allowance (2*A) γ) by ac_rfl).le.trans
      (add_le_add le_rfl hm))


def rate (a γ : ℝ) (K : ℝ≥0∞) := 2 * (holderCost a (a*γ) * K) +
  RootAux.Single.allowance (2 * (holderCost a (a*γ) * K)) γ

theorem finite_rate (hg : 0 ≤ γ) (hg' : γ < 1) (hj : a*γ < 2)
    {K : ℝ≥0∞} (hk : K ≠ ∞) : rate a γ K ≠ ∞ := by
  have hh : holderCost a (a*γ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ θ (a*γ) by unfold θ; linarith)
      ENNReal.ofReal_ne_top
  have hn := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) (ENNReal.mul_ne_top hh hk)
  exact ENNReal.add_ne_top.mpr ⟨hn,RootAux.Single.allowance_finite hn hg hg'⟩

variable [F.IsComplete P] [F.IsRightContinuous]

/-- This is the precise remaining estimate on the *weighted L² norm* of
    the stopped physical density. There is no assumption on the full clock. -/
def StoppedSquareMoment (P : Measure Ω) (δ : ℝ≥0) (a γ D x : ℝ) (c : Scheme a)
    (μ : FiniteMeasure ℝ) (u : Paths.Field Ω) (K : ℝ≥0∞) :=
  ∀ n : ℕ, (∫⁻ ω,
     heatEnergy D x u (hit δ a (amplitude c γ u) (n+1) ω) ω ^ (a*γ/2) ∂P) ≤
    K * ((ENNReal.ofReal (evolve μ D x))^(a*γ) +
      (∫⁻ ω, budget δ a D x (amplitude c γ u) (n+1) ω ∂P)^γ)

theorem from_stopped_square (h : SchemePath L c γ μ X u)
    (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128)
    {K : ℝ≥0∞} (hk : K ≠ ∞) (hin : StoppedSquareMoment P δ a γ D x c μ u K) :
    rate a γ K ≠ ∞ ∧
    energy P δ a γ D x c u ≤ (δ:ℝ≥0∞)^θ (a*γ) * rate a γ K *
      (1 + (ENNReal.ofReal (evolve μ D x))^(a*γ)) := by
  have had : RootAux.Admissible a γ := by
    cases L with
    | white W =>
      change WhitePath W c γ μ X u at h
      exact ⟨by norm_num,le_rfl,h.range.1,h.range.2⟩
    | @marked α N =>
      change MarkedPath N c γ μ X u at h
      exact ⟨α.property.1,α.property.2.le,h.range.1,h.range.2⟩
  have hj := (mul_lt_of_lt_one_right (zero_lt_one.trans had.lower) had.sub).trans_le had.upper
  have ht : 0 ≤ θ (a*γ) := by unfold θ; linarith
  have hh : holderCost a (a*γ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ht ENNReal.ofReal_ne_top
  have hd : (δ:ℝ≥0∞)^θ (a*γ) ≤ 1 := by
    simpa using ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hδ) ht
  refine ⟨finite_rate had.pos.le had.sub hj hk,remove_caps h ?_⟩
  intro n
  have hst := stopped_inputs h hD x (M:=(n:ℝ≥0∞)+1) (by finiteness)
  apply absorb had.pos.le had.sub hst.2.2.2.1.ne hd
  let b := amplitude c γ u
  let V := fun ω => heatEnergy D x u (hit δ a b (n+1) ω) ω ^ (a*γ/2)
  let A := (δ:ℝ≥0∞)^θ (a*γ) * holderCost a (a*γ)
  have hf : A ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_le_ne_top (by norm_num) hd) hh
  refine le_trans (b:=∫⁻ ω, A * V ω ∂P) ?_ ?_
  · exact lintegral_mono (fun ω => holder_strip had.lower.le had.pos had.sub hj
      (inputs h).2.2.2.predictable c hD hD' x (hit_le _) ω)
  rw [lintegral_const_mul' _ _ hf]
  refine (mul_le_mul_right (hin n) A).trans_eq ?_
  unfold A
  ac_rfl

#check @finite_rate
#print axioms finite_rate
#check @from_stopped_square
#print axioms from_stopped_square
#check @strip_power
#print axioms strip_power
#check @holder_strip
#print axioms holder_strip
#check @absorb
#print axioms absorb
end Unified.Local16.ShortInput05
