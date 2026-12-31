import Unified.DotTakeover.Group13BackRestart

/- Event absorption at the real deterministic cut. All conditional
   estimates use F r, whereas maximum_meas only uses the ambient space. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

theorem start_meas (ad : Adapted F X) (r : ℝ≥0) (x : ℝ) :
    Measurable[F r] (start X x r) :=
  Absorption.joint_heat.comp ((ad r).prodMk (measurable_const.prodMk measurable_const))

theorem exp_range (ha : 1 < a) (hγ : 1/a ≤ γ) : 0 ≤ γ ∧ 1 ≤ a*γ := by
  have hp := zero_lt_one.trans ha
  exact ⟨(one_div_pos.mpr hp).le.trans hγ, by rw [mul_comm]; exact (div_le_iff₀ hp).mp hγ⟩

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {Z : WhiteNoise P F} {δ : Index} {D : MarkedPRM δ P F}
    {d : Driver P F a} {c : Scheme a}

theorem absorb_after (r : ℝ≥0) (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < a) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a*1) w p ∂Clock.spaceTime 1) ≠ ∞)
    {V H : ℕ → Ω → ℝ≥0∞} {B : Ω → ℝ≥0∞} {D K L : ℝ≥0∞}
    (hD : D ≠ ∞) (hK : K ≠ ∞) (hL : L ≠ ∞)
    (hm : ∀ n, Measurable (V n))
    (hp : ∀ n, ∀ᵐ w ∂P, budget a 0 (pole 1 x 1 u) n w ≤ D * (V n w + B w))
    (he : ∀ n, ∀ᵐ w ∂P, H n w ≤ L * budget a 0 (pole 1 x 1 u) n w)
    (hv : ∀ n, ∀ G, MeasurableSet[F r] G → (∫⁻ w in G, V n w ∂P) ≤
      K * ∫⁻ w in G, H n w ^ γ ∂P) :
    P⁻[poleClock a 1 1 x 1 u | F r] ≤ᵐ[P] fun w =>
      stopConst γ D K L * P⁻[fun z => 1 + B z | F r] w := by
  apply Group13.fromEvents (F.le r)
  intro G hG
  let A := budget a 0 (pole 1 x 1 u)
  refine le_trans (b := ∫⁻ w in G, liminf (fun n => A n w) atTop ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hf] with w hw using clock_liminf hu ha zero_le_one x w hw
  refine (lintegral_liminf_le (f := A) (budget_meas hu a 1 x)).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans (absorb_event hD hK hL hg hg' n (budget_meas hu a 1 x n) (hm n)
    (budget_le ha 0 (pole 1 x 1 u) n) (ae_restrict_of_ae (hp n)) (ae_restrict_of_ae (he n))
    (hv n G hG))


def input (r : ℝ≥0) (x : ℝ) (b : Paths.Field Ω) := pole 1 x 1 (after r b)

def Budget (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (b : Paths.Field Ω) (a γ x : ℝ) (r : ℝ≥0) (K : ℝ≥0∞) :=
  P⁻[clock a 0 1 (input r x b) | F r] ≤ᵐ[P] fun w => K * (1 + datum X x a γ r w)

theorem finish_budget (hb : Paths.PredictableField F.predictable b)
    (ad : Adapted F X) (ha : 1 < a) (ha' : a ≤ 2)
    (hj : 1 ≤ a*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hf : fieldFinite P a (after r b))
    {K : ℝ≥0∞} (hK : K ≠ ∞) {Y : ℕ → ℝ≥0 → Ω → Conv.Space}
    (hm : ∀ n, Measurable[m] (maximum r 1 (Y n)))
    (hp : ∀ n, ∀ᵐ w ∂P, budget a 0 (input r x b) n w ≤ obsCost a (a*γ) *
      (maximum r 1 (Y n) w ^ (a*γ) + datum X x a γ r w))
    (hv : ∀ n, ∀ G, MeasurableSet[F r] G →
      (∫⁻ w in G, maximum r 1 (Y n) w ^ (a*γ) ∂P) ≤
        K * ∫⁻ w in G, clock a r 1 (unitInput a 1 x (after r b) n) w ^ γ ∂P) :
    Budget P F X b a γ x r (unitConst a γ K) := by
  have ha₀ := zero_lt_one.trans ha
  have ht := after_pred hb r
  have hB : Measurable[F r] (fun w => 1 + datum X x a γ r w) :=
    measurable_const.add ((start_meas ad r x).pow_const (a*γ)).ennreal_ofReal
  unfold Budget input
  rw [clock_pole ht ha₀.le zero_le_one]
  have he (n : ℕ) (w : Ω) : clock a r 1 (unitInput a 1 x (after r b) n) w ≤
      inputConst a * budget a 0 (pole 1 x 1 (after r b)) n w :=
    (clock_le ..).trans (unitInput_clock ha₀ 1 x (after r b) n w)
  have h := absorb_after (P := P) (x := x) (γ := γ) (B := datum X x a γ r)
    (V := fun n w => maximum r 1 (Y n) w ^ (a*γ))
    (H := fun n => clock a r 1 (unitInput a 1 x (after r b) n))
    r ht ha₀ hg hg' hf (obsCost_fin ha' hj (mul_lt_of_lt_one_right ha₀ hg'))
    hK (inputConst_finite ha₀) (fun n => (hm n).pow_const _) hp
    (fun n => ae_of_all P (he n)) hv
  rw [condLExp_eq_self (F.le r) P hB] at h
  exact h

theorem mild_input (q : Theory15.MildRead d μ X u b) :
    fieldFinite P a b ∧ (∀ᵐ w ∂P, Integrable (Conv.field 1 u w) volume) := by
  obtain ⟨M,_,h⟩ := q.convolution 1 zero_lt_one
  refine ⟨?_,h.mono fun _ hw => hw.2⟩
  unfold fieldFinite
  filter_upwards [q.all_windows] with w hw
  rw [strip_eq,mul_one]
  exact (hw 1).1.ne

theorem white_clock {e : Scheme 2} (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput Z 1 μ X (amplitude e γ u))
    (mild : Theory15.MildRead (.white Z) μ X u (amplitude e γ u))
    (hg₀ : 1/2 ≤ γ) (hg' : γ < 1) (x : ℝ) (hr : r < 1) :
    Budget P F X (amplitude e γ u) 2 γ x r (unitConst 2 γ (gaussianConstant (2*γ))) := by
  obtain ⟨hg,hj⟩ := exp_range (by norm_num : (1:ℝ)<2) hg₀
  obtain ⟨hf,hi⟩ := mild_input mild
  have ha : (0:ℝ)<2 := by norm_num
  let b := amplitude e γ u
  have hp := after_pred h.predictable r
  have hc := after_fieldFinite hf ha r
  have hc' : ∀ᵐ w ∂P, clock 2 0 1 (Conv.integrand 1 1 (after r b)) w ≠ ∞ := by
    unfold fieldFinite at hc
    filter_upwards [hc] with w hw using Conv.integrand_clock hp ha hw
  obtain ⟨M,j⟩ := walsh_exists Conv.basis Z (Conv.integrand_pred hp 1 1) hc'
  have hm := white_restart data h hi j
  obtain ⟨Y,jy⟩ := white_output Z hp 1 x
  have js := fun n => white_cut (jy n) (unit_zero 2 x b n r)
  refine finish_budget (Y := Y) h.predictable data.adapted (by norm_num) le_rfl hj hg hg' hc
    ENNReal.ofReal_ne_top
    (fun n => maximum_meas (js n).1 (fun w => ((js n).2.1 w).isCadlag) r 1) ?_ ?_
  · intro n
    exact cap_bound (x := x) (Y := Y n) data.predictable h.predictable (by norm_num) le_rfl
      hj hg hg' (amplitude_le (v := u) e hg hg'.le) hr hm n (js n).zero
      (white_before_cap hp j (jy n))
  intro n G hG
  have hq := (js n).gaussian_maximal_clock hG hj
  rw [show 2*γ/2 = γ by ring] at hq
  exact hq

theorem jump_clock {e : Scheme δ.val} (data : Paths.WeakData P F δ.val μ X u)
    (h : Stable.RootInput D 1 μ X (amplitude e γ u))
    (mild : Theory15.MildRead (.marked D) μ X u (amplitude e γ u))
    (hg₀ : 1/δ.val ≤ γ) (hg' : γ < 1) (x : ℝ) (hr : r < 1) :
    Budget P F X (amplitude e γ u) δ.val γ x r
      (unitConst δ.val γ (poissonConstant δ (δ.val*γ))) := by
  obtain ⟨hg,hj⟩ := exp_range δ.property.1 hg₀
  obtain ⟨hf,hi⟩ := mild_input mild
  have ha := zero_lt_one.trans δ.property.1
  let b := amplitude e γ u
  have hp := after_pred h.predictable r
  have hc := after_fieldFinite hf ha r
  have hc' : ∀ᵐ w ∂P, clock δ.val 0 1 (Conv.integrand 1 1 (after r b)) w ≠ ∞ := by
    unfold fieldFinite at hc
    filter_upwards [hc] with w hw using Conv.integrand_clock hp ha hw
  obtain ⟨M,j⟩ := Tail.jump_exists Conv.basis D (Conv.integrand_pred hp 1 1) MeasurableSet.univ hc'
  have hm := jump_restart data h hi hc' j
  obtain ⟨Y,jy⟩ := jump_output D MeasurableSet.univ hp 1 x
  have js := fun n => jump_cut (jy n) (unit_zero δ.val x b n r)
  refine finish_budget (Y := Y) h.predictable data.adapted δ.property.1 δ.property.2.le
    hj hg hg' hc ENNReal.ofReal_ne_top
    (fun n => maximum_meas (js n).1 (js n).2.1 r 1) ?_ ?_
  · intro n
    exact cap_bound (x := x) (Y := Y n) data.predictable h.predictable δ.property.1 δ.property.2.le
      hj hg hg' (amplitude_le (v := u) e hg hg'.le) hr hm n (js n).zero
      (jump_before_cap hp hc' MeasurableSet.univ j (jy n))
  intro n G hG
  have hq := (js n).moment (unitInput_pred hp δ.val 1 x n) MeasurableSet.univ hG hj
    (mul_lt_of_lt_one_right ha hg')
  rw [mul_div_cancel_left₀ _ ha.ne'] at hq
  exact hq

end Group13.Back
#check Group13.Back.white_clock
#check Group13.Back.jump_clock
#print axioms Group13.Back.white_clock
#print axioms Group13.Back.jump_clock
