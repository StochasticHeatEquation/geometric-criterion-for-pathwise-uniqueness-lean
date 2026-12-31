import Unified.DotTakeover.OriginalClockPaths05

/-! V8 short-regularized-clock-proof. Exact weighted mass input in the full
    parameter range, plus the complete clock at the admissible endpoint. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.ShortInput05
open RegularizedBounds HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {a γ x D : ℝ} {δ : ℝ≥0} {L : ClockRoot.Driver P F a} {c : Scheme a}

def w (D x : ℝ) (p : ℝ × ℝ) := heatKernel (D-p.1) (x-p.2)

theorem w_meas (D x : ℝ) : Measurable (w D x) := by
  unfold w heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
    (by fun_prop) measurable_const

theorem w_le (hD : 1 + (δ:ℝ) ≤ D) {p : ℝ × ℝ} (ht : p.1 ≤ (δ:ℝ)) (x : ℝ) :
    w D x p ≤ 1 := by
  have hv : 1 ≤ D-p.1 := by linarith
  have hp := zero_lt_one.trans_le hv
  unfold w
  apply (heatKernel_le_at_zero hp _).trans
  have hπ : 1 ≤ 2 * Real.pi * (D-p.1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hv
  simpa [heatKernel,hp] using inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hπ)

theorem mass_slice (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (hd : t < D) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (w D x (t,y)) * ENNReal.ofReal (evolve μ t y)) =
      ENNReal.ofReal (evolve μ D x) := by
  have he := HeatStart.semigroup μ (sub_pos.mpr hd) ht x
  rw [sub_add_cancel] at he
  have hm : Measurable (fun y => w D x (t,y) * evolve μ t y) :=
    ((w_meas D x).mul (evolve_meas μ)).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y => w D x (t,y) * evolve μ t y) := by
    refine ((HeatStart.integrable μ ht).const_mul (heatKernel (D-t) 0)).mono
      hm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ w D x (t,y) from heatKernel_nonneg _ _) (HeatStart.nonneg μ t y)),
      Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg μ t y))]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero (sub_pos.mpr hd) _)
      (HeatStart.nonneg μ t y)
  have h := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg μ t y))
  rw [← he]
  simpa only [w,ENNReal.ofReal_mul (heatKernel_nonneg _ _)] using h.symm

theorem weighted_mass (data : Paths.WeakData P F a μ X u)
    (law : RegularizedBounds.Heat P F μ X u) (hd : (δ:ℝ) < D) (x : ℝ) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (w D x p) * value u ω p ∂Clock.spaceTime δ ∂P) =
      ENNReal.ofReal ((δ:ℝ) * evolve μ D x) := by
  let H := fun ω p => ENNReal.ofReal (w D x p) * value u ω p
  have hm : Measurable (Function.uncurry H) :=
    ((w_meas D x).ennreal_ofReal.comp measurable_snd).mul (value_meas data.predictable)
  letI : SFinite (Clock.spaceTime δ) := by unfold Clock.spaceTime; infer_instance
  rw [lintegral_lintegral_swap (f:=H) hm.aemeasurable]
  have hm' := field_mean data law.law δ
  rw [← RegularizedBounds.window] at hm'
  calc
    _ = ∫⁻ p, ENNReal.ofReal (w D x p) * ENNReal.ofReal (evolve μ p.1 p.2)
          ∂Clock.spaceTime δ := by
      apply lintegral_congr_ae
      filter_upwards [hm'] with p hp
      unfold H
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hp]
    _ = ∫⁻ _t in Ioc (0:ℝ) (δ:ℝ), ENNReal.ofReal (evolve μ D x) := by
      have hg : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (w D x p) *
          ENNReal.ofReal (evolve μ p.1 p.2)) :=
        (w_meas D x).ennreal_ofReal.mul (evolve_meas μ).ennreal_ofReal
      rw [Clock.spaceTime,lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mass_slice μ ht.1 (ht.2.trans_lt hd) x
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm,
        ENNReal.ofReal_mul (show 0 ≤ (δ:ℝ) from δ.val_nonneg)]

def energy (P : Measure Ω) (δ : ℝ≥0) (a γ D x : ℝ) (c : Scheme a) (u : Paths.Field Ω) :=
  ∫⁻ ω, ∫⁻ p : ℝ × ℝ,
    ENNReal.ofReal (|w D x p * (amplitude c γ u p.1.toNNReal ω p.2 : ℝ)| ^ a)
      ∂Clock.spaceTime δ ∂P

theorem growth (ha : 1 ≤ a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (c : Scheme a) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) (x D : ℝ) :
    |w D x p * (amplitude c γ u p.1.toNNReal ω p.2 : ℝ)| ^ a ≤
      (w D x p)^a * (u p.1.toNNReal ω p.2 : ℝ)^(a*γ) := by
  have hw : 0 ≤ w D x p := heatKernel_nonneg _ _
  have hy : 0 ≤ (u p.1.toNNReal ω p.2 : ℝ) := NNReal.coe_nonneg _
  rw [abs_of_nonneg (mul_nonneg hw (NNReal.coe_nonneg _)),Real.mul_rpow hw (NNReal.coe_nonneg _),
    mul_comm a γ,Real.rpow_mul hy]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (NNReal.coe_nonneg _)
    (amplitude_le c hg hg' _ _ _) (zero_le_one.trans ha)) (Real.rpow_nonneg hw _)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem inputs (h : SchemePath L c γ μ X u) :
    1 ≤ a ∧ 0 ≤ γ ∧ γ < 1 ∧ Paths.WeakData P F a μ X u := by
  cases L with
  | white W =>
    change WhitePath W c γ μ X u at h
    exact ⟨by norm_num,le_trans (by norm_num) h.range.1,h.range.2,h.data⟩
  | @marked α N =>
    change MarkedPath N c γ μ X u at h
    have ha := α.property.1.le
    exact ⟨ha,(div_nonneg zero_le_one (zero_le_one.trans ha)).trans h.range.1,
      h.range.2,h.data⟩

/-- This identity, including the starting mass m, holds at every admissible
    exponent, without assuming a separately supplied density version. -/
theorem original_mass (h : SchemePath L c γ μ X u) (hD : 1 + (δ:ℝ) ≤ D) (x : ℝ) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (w D x p) * value u ω p ∂Clock.spaceTime δ ∂P) =
      ENNReal.ofReal ((δ:ℝ) * evolve μ D x) :=
  weighted_mass (inputs h).2.2.2 (regularized_bounds h (B:=μ.mass) le_rfl).1.heat
    (by linarith) x

theorem critical (h : SchemePath L c γ μ X u) (hj : a*γ = 1)
    (hD : 1 + (δ:ℝ) ≤ D) (x : ℝ) :
    energy P δ a γ D x c u ≤ ENNReal.ofReal ((δ:ℝ) * evolve μ D x) := by
  obtain ⟨ha,hg,hg',_⟩ := inputs h
  rw [← original_mass h hD x]
  apply lintegral_mono
  intro ω
  apply lintegral_mono_ae
  rw [RegularizedBounds.window]
  filter_upwards [ae_restrict_mem (RegularizedBounds.strip_meas δ)] with p hp
  have hw : 0 ≤ w D x p := heatKernel_nonneg _ _
  have hl := growth ha hg hg'.le c u ω p x D
  rw [hj,Real.rpow_one] at hl
  have hw' : w D x p ^ a ≤ w D x p := by
    have hw0 : 0 < w D x p := heatKernel_pos (show 0 < D-p.1 by linarith [hp.1.2]) _
    simpa using Real.rpow_le_rpow_of_exponent_ge hw0 (w_le hD hp.1.2.le x) ha
  change _ ≤ ENNReal.ofReal (w D x p) * (u p.1.toNNReal ω p.2 : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal (p:=u _ _ _),← ENNReal.ofReal_mul hw]
  exact ENNReal.ofReal_le_ofReal
    (hl.trans (mul_le_mul_of_nonneg_right hw' (NNReal.coe_nonneg _)))

theorem critical_paper (h : SchemePath L c γ μ X u) (hj : a*γ = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 1 + (δ:ℝ) ≤ D) (_ : D ≤ 128) (x : ℝ) :
    energy P δ a γ D x c u ≤ ENNReal.ofReal
      ((δ:ℝ)^(1-a*γ/2) * (1 + (evolve μ D x)^(a*γ))) := by
  apply (critical h hj hD x).trans
  apply ENNReal.ofReal_le_ofReal
  rw [hj,Real.rpow_one]
  have hd : (δ:ℝ) ≤ (δ:ℝ)^(1-1/(2:ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (show 0 < (δ:ℝ) from hδ) (show (δ:ℝ) ≤ 1 from hδ')
      (show 1-1/(2:ℝ) ≤ 1 by norm_num)
  exact mul_le_mul hd (le_add_of_nonneg_left zero_le_one) (HeatStart.nonneg _ _ _)
    (Real.rpow_nonneg δ.val_nonneg _)


open ClockRoot
open scoped Unified.Conv
open SHEClosed.Actual (amplitude_pred)

def cost (a D x : ℝ) (b : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :=
  ENNReal.ofReal (|w D x p * (b p.1.toNNReal ω p.2 : ℝ)| ^ a)

def budget (δ : ℝ≥0) (a D x : ℝ) (b : Paths.Field Ω) (m : ℝ≥0∞) (ω : Ω) :=
  ∫⁻ p, cost a D x b ω p ∂Clock.spaceTime (hit δ a b m ω)

variable {b : Paths.Field Ω} {M : ℝ≥0∞}

theorem budget_meas (hb : Paths.PredictableField F.predictable b) :
    Measurable (budget δ a D x b M) := by
  let E := {p : Ω × ℝ × ℝ | p.2.1 < (hit δ a b M p.1 : ℝ)}
  have he : MeasurableSet E := measurableSet_lt measurable_snd.fst
    (NNReal.continuous_coe.measurable.comp
      ((hit_meas (T:=δ) (a:=a) (m:=M) hb).comp measurable_fst))
  have hcost : Measurable (Function.uncurry (cost a D x b)) :=
    (((((w_meas D x).comp measurable_snd).mul (read_meas hb).ennreal_toReal).norm).pow_const a).ennreal_ofReal
  have eq : budget δ a D x b M = fun ω =>
      ∫⁻ p, E.indicator (Function.uncurry (cost a D x b)) (ω,p) ∂Clock.spaceTime δ := by
    funext ω
    unfold budget
    rw [← restrict_lt (hit_le ω : hit δ a b M ω ≤ δ),
      ← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
    rfl
  rw [eq]
  unfold Clock.spaceTime
  exact (hcost.indicator he).lintegral_prod_right'

theorem budget_le (ha : 0 ≤ a) (hD : 1 + (δ:ℝ) ≤ D)
    (x : ℝ) (b : Paths.Field Ω) (M : ℝ≥0∞) (ω : Ω) :
    budget δ a D x b M ω ≤ M := by
  refine le_trans ?_ (cap_B (T:=δ) (a:=a) (v:=b) (m:=M) ω)
  unfold budget B accrued
  apply lintegral_mono_ae
  rw [RegularizedBounds.window]
  filter_upwards [ae_restrict_mem (RegularizedBounds.strip_meas _)] with p hp
  have ht : p.1 ≤ (δ:ℝ) := hp.1.2.le.trans (NNReal.coe_le_coe.mpr (hit_le _))
  have hw : 0 ≤ w D x p := heatKernel_nonneg _ _
  have hy : 0 ≤ (b p.1.toNNReal ω p.2 : ℝ) := NNReal.coe_nonneg _
  unfold cost Clock.power
  rw [abs_of_nonneg (mul_nonneg hw hy),← ENNReal.ofReal_coe_nnreal (p:=b _ _ _),
    ENNReal.ofReal_rpow_of_nonneg hy ha]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hw hy)
    (mul_le_of_le_one_left hy (w_le hD ht x)) ha)

/-- Finite capped weighted clocks and the actual same-driver stopped
    convolution, with identification on the random strip. -/
theorem stopped_inputs (h : SchemePath L c γ μ X u)
    (hD : 1 + (δ:ℝ) ≤ D) (x : ℝ) (hM : M ≠ ∞) :
    let b := amplitude c γ u
    IsStoppingTime F (fun ω => (hit δ a b M ω : WithTop ℝ≥0)) ∧
    Measurable (budget δ a D x b M) ∧
    (∀ ω, budget δ a D x b M ω ≤ M) ∧
    (∫⁻ ω, budget δ a D x b M ω ∂P) < ∞ ∧
    ∃ N, L.Integral Conv.basis δ (input δ a b M) N ∧
      PreEq P δ a b u M (U δ μ N) := by
  let b := amplitude c γ u
  have ha : 0 < a := zero_lt_one.trans_le (inputs h).1
  obtain ⟨hu,hf,J,j,hr⟩ := ClockRoot.original h.original_equation05 δ
  have hb := amplitude_pred c γ hu
  have hle := budget_le ha.le hD x b M
  refine ⟨hit_stop hb,budget_meas hb,hle,?_,?_⟩
  · apply lt_of_le_of_lt (lintegral_mono hle)
    simpa only [lintegral_const,measure_univ,mul_one] using hM.lt_top
  · have hp := input_pred (T:=δ) (m:=M) (a:=a) hb
    obtain ⟨N,l⟩ := realize L hp (ae_of_all _ (stopped_energy_finite ha hb hM))
    exact ⟨N,l,pre_eq hb hf hM j hr l⟩

/-- The weighted clock can be uncapped by the *unweighted* pathwise
    clock. Its finiteness is obtained from the actual weak equation. -/
theorem remove_caps (h : SchemePath L c γ μ X u) {C : ℝ≥0∞}
    (hb : ∀ n : ℕ, (∫⁻ ω, budget δ a D x (amplitude c γ u) (n+1) ω ∂P) ≤ C) :
    energy P δ a γ D x c u ≤ C := by
  obtain ⟨hu,hf,_⟩ := ClockRoot.original h.original_equation05 δ
  have hp := amplitude_pred c γ hu
  apply RootAux.fatou (X:=fun n : ℕ => budget δ a D x (amplitude c γ u) (n+1))
    (accrued a (amplitude c γ u)) (ae_of_all _ (accrued_mono _ _)) hf
    (fun _ => budget_meas hp) _ hb
  filter_upwards with ω n ht
  change hit δ a (amplitude c γ u) (n+1) ω = δ at ht
  rw [budget,ht]
  exact le_rfl

#check @budget_meas
#print axioms budget_meas
#check @budget_le
#print axioms budget_le
#check @stopped_inputs
#print axioms stopped_inputs
#check @remove_caps
#print axioms remove_caps
#check @weighted_mass
#print axioms weighted_mass
#check @original_mass
#print axioms original_mass
#check @growth
#print axioms growth
#check @critical
#print axioms critical
#check @critical_paper
#print axioms critical_paper
end Unified.Local16.ShortInput05
