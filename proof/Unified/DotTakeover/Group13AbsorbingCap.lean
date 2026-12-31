import Unified.DotTakeover.Group13AbsorbingScalar
import Unified.Local17.BackwardStop
import Unified.ConvMild

/-! Endpoint cap, absorption on each original initial event, and Fatou.
The remaining input in each driver theorem is the pair of pathwise
inequalities for the weighted stopped output. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open scoped NNReal ENNReal Unified.Conv
noncomputable section

namespace Group13.Absorbing

variable {Ω : Type*} {u : Paths.Field Ω} {α γ x : ℝ}

theorem cutoff_strict (n : ℕ) : cutoff n < 1 := by
  rw [cutoff]
  split
  · exact zero_lt_one
  · rename_i hn
    exact Real.toNNReal_lt_toNNReal_iff (by norm_num : (0:ℝ)<1) |>.mpr
      (sub_lt_self _ (by positivity))

theorem cutoff_exhausts {s : ℝ≥0} (hs : s < 1) :
    ∀ᶠ n in atTop, s ≤ cutoff n := by
  have hh : (s:ℝ) < 1 := by exact_mod_cast hs
  have hp := sub_pos.mpr hh
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (1 - (s:ℝ)))
  filter_upwards [eventually_ge_atTop k] with n hn
  have ha : 1 / (1 - (s:ℝ)) < n := hk.trans_le (Nat.cast_le.mpr hn)
  have hb : (0:ℝ) < n := (one_div_pos.mpr hp).trans ha
  have h : 1 / (n:ℝ) < 1 - (s:ℝ) := by
    rw [div_lt_iff₀ hb, mul_comm]
    exact (div_lt_iff₀ hp).mp ha
  have he : (s:ℝ) ≤ 1-1/(n:ℝ) := by linarith
  have hn0 : n ≠ 0 := by exact_mod_cast hb.ne'
  rw [cutoff,ite_eq_right hn0]
  exact (Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans he)).mpr he

theorem clock_from_below (α : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (w : Ω) :
    clock α 0 1 H w = ⨆ n, clock α 0 (cutoff n) H w := by
  have he : (⋃ n, Ioc (0:ℝ) (cutoff n : ℝ)) = Ioo 0 1 := by
    ext r
    constructor
    · intro hr
      obtain ⟨n,hn⟩ := mem_iUnion.mp hr
      exact ⟨hn.1, hn.2.trans_lt (by exact_mod_cast cutoff_strict n)⟩
    · intro hr
      have hr' : r.toNNReal < 1 := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr.1.le,NNReal.coe_one]
        exact hr.2
      obtain ⟨n,hn⟩ := (cutoff_exhausts hr').exists
      exact mem_iUnion.mpr ⟨n,hr.1,Real.toNNReal_le_iff_le_coe.mp hn⟩
  have hd : Directed (· ⊆ ·) (fun n => Ioc (0:ℝ) (cutoff n : ℝ)) := by
    intro i j
    rcases le_total (cutoff i) (cutoff j) with h|h
    · exact ⟨j,Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h),Subset.rfl⟩
    exact ⟨i,Subset.rfl,Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h)⟩
  simp only [clock,NNReal.coe_zero,NNReal.coe_one]
  rw [← restrict_Ioo_eq_restrict_Ioc, ← he, setLIntegral_iUnion_of_directed _ hd]

theorem clock_lower (α : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (w : Ω)
    (d : ℕ → ℝ≥0) (hd : ∀ s < 1, ∀ᶠ n in atTop, s ≤ d n) :
    clock α 0 1 H w ≤ liminf (fun n => clock α 0 (d n) H w) atTop := by
  rw [clock_from_below]
  apply iSup_le
  intro j
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hd (cutoff j) (cutoff_strict j)] with n hn
  exact lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hn))

def offset (γ : ℝ) (D : ℝ≥0∞) := D * (D ^ (1/(1-γ))) ^ γ

theorem offset_finite {D : ℝ≥0∞} (hD : D ≠ ∞) (hg : 0 ≤ γ) (hg' : γ < 1) :
    offset γ D ≠ ∞ :=
  ENNReal.mul_ne_top hD
    (ENNReal.rpow_lt_top_of_nonneg hg
      (ENNReal.rpow_lt_top_of_nonneg
        (div_nonneg zero_le_one (sub_nonneg.mpr hg'.le)) hD).ne).ne

theorem offset_absorb (hg : 0 ≤ γ) (hg' : γ < 1) (D z : ℝ≥0∞) :
    D * z^γ ≤ z + offset γ D := by
  have h := sub_pos.mpr hg'
  rcases le_total z (D^(1/(1-γ))) with hl|hl
  · exact le_add_left (mul_le_mul_right (ENNReal.rpow_le_rpow hl hg) D)
  have hb := ENNReal.rpow_le_rpow hl h.le
  rw [← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ h.ne',ENNReal.rpow_one] at hb
  refine le_add_right ((mul_le_mul_left hb _).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ h.le hg,sub_add_cancel,ENNReal.rpow_one]

def stopConst (γ : ℝ) (D K L : ℝ≥0∞) :=
  2*D + offset γ (2*D*(K*L^γ))

theorem stopConst_finite {D K L : ℝ≥0∞} (hD : D ≠ ∞) (hK : K ≠ ∞) (hL : L ≠ ∞)
    (hg : 0 ≤ γ) (hg' : γ < 1) : stopConst γ D K L ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hD,
    offset_finite (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD)
      (ENNReal.mul_ne_top hK (ENNReal.rpow_lt_top_of_nonneg hg hL).ne)) hg hg'⟩

section Absorb
variable [m : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]

theorem absorb_event {A V H B : Ω → ℝ≥0∞} {D K L : ℝ≥0∞}
    (hD : D ≠ ∞) (hK : K ≠ ∞) (hL : L ≠ ∞)
    (hg : 0 ≤ γ) (hg' : γ < 1) (n : ℕ)
    (hA : Measurable A) (hV : Measurable V)
    (hc : ∀ w, A w ≤ n)
    (hp : ∀ᵐ w ∂Q, A w ≤ D * (V w + B w))
    (he : ∀ᵐ w ∂Q, H w ≤ L * A w)
    (hv : (∫⁻ w, V w ∂Q) ≤ K * ∫⁻ w, H w ^ γ ∂Q) :
    (∫⁻ w, A w ∂Q) ≤ stopConst γ D K L * ∫⁻ w, 1 + B w ∂Q := by
  let R := 2*D*(K*L^γ)
  have hR : R ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD)
    (ENNReal.mul_ne_top hK (ENNReal.rpow_lt_top_of_nonneg hg hL).ne)
  have hi : (∫⁻ w, A w ∂Q) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => (n:ℝ≥0∞)) hc)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)
  have h₁ : (∫⁻ w, A w ∂Q) ≤ D * ((∫⁻ w, V w ∂Q) + ∫⁻ w, B w ∂Q) := by
    rw [← lintegral_add_left hV, ← lintegral_const_mul' _ _ hD]
    exact lintegral_mono_ae hp
  have h₂ : (∫⁻ w, V w ∂Q) ≤ (K*L^γ) * ∫⁻ w, A w ^ γ ∂Q := by
    apply hv.trans
    rw [mul_assoc K,← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hg hL).ne]
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [he] with w hw
    exact (ENNReal.rpow_le_rpow hw hg).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hg)
  have h₃ : R * (∫⁻ w, A w ^ γ ∂Q) ≤ (∫⁻ w, A w ∂Q) + offset γ R * Q univ := by
    rw [← lintegral_const_mul' _ _ hR, ← lintegral_const, ← lintegral_add_left hA]
    exact lintegral_mono fun w => offset_absorb hg hg' R (A w)
  have hu : offset γ R ≤ stopConst γ D K L := le_add_self
  have hu' : 2*D ≤ stopConst γ D K L := le_self_add
  apply (ENNReal.add_le_add_iff_left hi).mp
  rw [← two_mul, lintegral_add_left measurable_const, lintegral_const, one_mul]
  calc
    _ ≤ 2 * (D * ((K*L^γ)*(∫⁻ w, A w ^ γ ∂Q) + ∫⁻ w, B w ∂Q)) :=
      mul_le_mul_right (h₁.trans (mul_le_mul_right (add_le_add h₂ le_rfl) D)) 2
    _ = R * (∫⁻ w, A w ^ γ ∂Q) + (2*D) * ∫⁻ w, B w ∂Q := by
      rw [← mul_assoc, mul_add, ← mul_assoc]
    _ ≤ ((∫⁻ w, A w ∂Q) + offset γ R * Q univ) + (2*D) * ∫⁻ w, B w ∂Q :=
      add_le_add h₃ le_rfl
    _ ≤ _ := by
      rw [add_assoc, mul_add (stopConst γ D K L)]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_left hu _) (mul_le_mul_left hu' _))

end Absorb

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-- Cut exactly at the energy stop of the pole and before its singularity.
Only the unweighted coefficient budget is needed for convergence. -/
theorem cap_exhausts (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < α) (hg : 0 ≤ γ) (x : ℝ) (w : Ω)
    (hf : (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    (s : ℝ≥0) (hs : s < 1) :
    ∀ᶠ n in atTop, s ≤ cap α 0 (pole 1 x γ u) n w := by
  have hz : Clock.spaceTime s ≤ Clock.spaceTime 1 :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs.le)) le_rfl) le_rfl
  have hl : (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime s) < ∞ :=
    lt_of_le_of_lt (lintegral_mono' hz le_rfl) (lt_top_iff_ne_top.mpr hf)
  have he : pathEnergy (control α 0 (pole 1 x γ u)) s w ≠ ∞ := by
    rw [energy_eq ha,min_eq_left hs.le,clock_pole hu ha.le hg]
    exact (poleClock_short ha.le hs x γ u w hl).ne
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt he
  filter_upwards [eventually_ge_atTop k,cutoff_exhausts hs] with n hn hcut
  rw [← WithTop.coe_le_coe,cap_coe]
  refine le_min ?_ (WithTop.coe_le_coe.mpr hcut)
  rw [← not_lt,energyStop_lt_iff]
  rintro ⟨v,hv,hc⟩
  exact hk.not_ge ((Nat.cast_le.mpr hn).trans (hc.le.trans (pathEnergy_mono _ _ hv.le)))

theorem clock_liminf (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < α) (hg : 0 ≤ γ) (x : ℝ) (w : Ω)
    (hf : (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime 1) ≠ ∞) :
    poleClock α 1 1 x γ u w ≤
      liminf (fun n => budget α 0 (pole 1 x γ u) n w) atTop := by
  simp_rw [budget_eq ha]
  rw [← clock_pole hu ha.le hg]
  exact clock_lower _ _ _ _ (cap_exhausts hu ha hg x w hf)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem budget_meas (hu : Paths.PredictableField F.predictable u) (α γ x : ℝ) (n : ℕ) :
    Measurable (budget α 0 (pole 1 x γ u) n) := by
  have hp : SheTheorem.PredictableField F (pole 1 x γ u) := pole_pred hu 1 x γ
  have hq : Pred F (stopped α 0 (pole 1 x γ u) n) :=
    hp.stopField (cap_stop hp α 0 n)
  exact hq.clock α 0 1

/-- The two inequalities on the output are pathwise. They contain no
conditional moment, uniform integrability or finiteness at the terminal
pole. The nonlinear absorption is performed on each initial event. -/
theorem close_unit_budget (hu : Paths.PredictableField F.predictable u)
    (ha : 0 < α) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    {V H : ℕ → Ω → ℝ≥0∞} {B : Ω → ℝ≥0∞} {D K L : ℝ≥0∞}
    (hD : D ≠ ∞) (hK : K ≠ ∞) (hL : L ≠ ∞)
    (hm : ∀ n, Measurable (V n))
    (hp : ∀ n, ∀ᵐ w ∂P, budget α 0 (pole 1 x γ u) n w ≤ D * (V n w + B w))
    (he : ∀ n, ∀ᵐ w ∂P, H n w ≤ L * budget α 0 (pole 1 x γ u) n w)
    (hv : ∀ n, ∀ G, MeasurableSet[F 0] G → (∫⁻ w in G, V n w ∂P) ≤
      K * ∫⁻ w in G, H n w ^ γ ∂P) :
    P⁻[poleClock α 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      stopConst γ D K L * P⁻[fun z => 1 + B z | F 0] w := by
  apply Group13.fromEvents (F.le 0)
  intro G hG
  let A := budget α 0 (pole 1 x γ u)
  refine le_trans (b := ∫⁻ w in G, liminf (fun n => A n w) atTop ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hf] with w hw using clock_liminf hu ha hg x w hw
  refine (lintegral_liminf_le (f := A) (budget_meas hu α γ x)).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans (absorb_event hD hK hL hg hg' n (budget_meas hu α γ x n) (hm n)
    (budget_le ha 0 (pole 1 x γ u) n) (ae_restrict_of_ae (hp n)) (ae_restrict_of_ae (he n))
    (hv n G hG))

variable {Y : ℕ → ℝ≥0 → Ω → Conv.Space}
    {H : ℕ → ℝ≥0 → Ω → ℝ → Conv.Space} {D L : ℝ≥0∞} {B : Ω → ℝ≥0∞}

/-- H is the capped weighted input, Y its actual integral. -/
theorem close_white_budget {W : WhiteNoise P F}
    (hu : Paths.PredictableField F.predictable u)
    (hj : 1 ≤ 2*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    (hD : D ≠ ∞) (hL : L ≠ ∞)
    {h : ∀ n, Pred F (H n)} {hc : ∀ n, ∀ᵐ w ∂P, clock 2 0 1 (H n) w ≠ ∞}
    (j : ∀ n, Walsh W Conv.basis (h n) (hc n) (Y n))
    (hp : ∀ n, ∀ᵐ w ∂P, budget 2 0 (pole 1 x γ u) n w ≤
      D * (maximum 0 1 (Y n) w ^ (2*γ) + B w))
    (he : ∀ n, ∀ᵐ w ∂P, clock 2 0 1 (H n) w ≤ L * budget 2 0 (pole 1 x γ u) n w) :
    P⁻[poleClock 2 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      stopConst γ D (gaussianConstant (2*γ)) L * P⁻[fun z => 1 + B z | F 0] w := by
  refine close_unit_budget hu (by norm_num) hg hg' hf hD ENNReal.ofReal_ne_top hL
    (fun n => (maximum_meas (j n).1 (fun w => ((j n).2.1 w).isCadlag) 0 1).pow_const _)
    hp he ?_
  intro n G hG
  have hi := (j n).gaussian_maximal_clock hG hj
  rw [show 2*γ/2 = γ by ring] at hi
  exact hi

theorem close_jump_budget {a : Index} {R : MarkedPRM a P F} {S : Set Point}
    (hu : Paths.PredictableField F.predictable u)
    (hj : 1 ≤ a.val*γ) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime 1) ≠ ∞)
    (hD : D ≠ ∞) (hL : L ≠ ∞)
    (h : ∀ n, Pred F (H n)) (hS : MeasurableSet S)
    (j : ∀ n, Jump Conv.basis R (H n) 0 1 S (Y n))
    (hp : ∀ n, ∀ᵐ w ∂P, budget a.val 0 (pole 1 x γ u) n w ≤
      D * (maximum 0 1 (Y n) w ^ (a.val*γ) + B w))
    (he : ∀ n, ∀ᵐ w ∂P, clock a.val 0 1 (H n) w ≤
      L * budget a.val 0 (pole 1 x γ u) n w) :
    P⁻[poleClock a.val 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      stopConst γ D (poissonConstant a (a.val*γ)) L * P⁻[fun z => 1 + B z | F 0] w := by
  have ha := zero_lt_one.trans a.property.1
  refine close_unit_budget hu ha hg hg' hf hD ENNReal.ofReal_ne_top hL
    (fun n => (maximum_meas (j n).1 (j n).2.1 0 1).pow_const _) hp he ?_
  intro n G hG
  have hi := (j n).moment (h n) hS hG hj (mul_lt_of_lt_one_right ha hg')
  rw [mul_div_cancel_left₀ _ ha.ne'] at hi
  exact hi

end Group13.Absorbing

#check Group13.Absorbing.close_white_budget
#check Group13.Absorbing.close_jump_budget
#print axioms Group13.Absorbing.cap_exhausts
#print axioms Group13.Absorbing.clock_liminf
#print axioms Group13.Absorbing.absorb_event
#print axioms Group13.Absorbing.close_unit_budget
#print axioms Group13.Absorbing.close_white_budget
#print axioms Group13.Absorbing.close_jump_budget
