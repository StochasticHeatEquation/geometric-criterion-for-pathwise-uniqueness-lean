import Unified.DotTakeover.Group13AbsorbingCap
import Unified.DotTakeover.Group13AbsorbingCompact

/-! From an endpoint conditional clock bound to actual Walsh and retained
compensated scalar convolutions. Level sets and countably many supporting
affine bounds avoid any unconditional integrability of the start. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem Unified.Theory12.HAP
open scoped NNReal ENNReal
noncomputable section

namespace Group13.Absorbing

theorem root_envelope {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {d : ℝ≥0∞} (hd : d ≠ 0)
    (hd' : d ≠ ∞) (z : ℝ≥0∞) : z^p ≤ d^p + (d^p*d⁻¹)*z := by
  rcases le_total z d with h|h
  · exact le_add_right (ENNReal.rpow_le_rpow h hp)
  have he : 1 ≤ d⁻¹*z := by
    exact (ENNReal.inv_mul_cancel hd hd').symm.le.trans (mul_le_mul_right h _)
  have hm : (d⁻¹*z)^p ≤ d⁻¹*z := by
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le he hp'
  apply le_add_left
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hm _)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp, ← mul_assoc, ENNReal.mul_inv_cancel hd hd', one_mul]

theorem root_choose {α γ m : ℝ} {V A K : ℝ≥0∞} (ha : 1 < α) (hm : 0 ≤ m)
    (hb : A ≤ K * (1 + ENNReal.ofReal (m^(α*γ))))
    (hv : ∀ n : ℕ, 0 < n → V ≤ (n:ℝ≥0∞)^(1/α) + ((n:ℝ≥0∞)^(1/α)*(n:ℝ≥0∞)⁻¹)*A) :
    V ≤ ((1+K)*2) * ENNReal.ofReal (1+m^γ) := by
  have ha' := zero_lt_one.trans ha
  have hp : 0 ≤ 1/α := (one_div_pos.mpr ha').le
  have hp' : 1/α ≤ 1 := (div_le_one ha').mpr ha.le
  have hm' := Real.rpow_nonneg hm (α*γ)
  let n := ⌈1+m^(α*γ)⌉₊
  have hn : 1+m^(α*γ) ≤ (n:ℝ) := Nat.le_ceil _
  have hpos : (0:ℝ) < n := (add_pos_of_pos_of_nonneg zero_lt_one hm').trans_le hn
  have hn0 : 0 < n := by exact_mod_cast hpos
  have hne : (n:ℝ≥0∞) ≠ 0 := by positivity
  have htop : (n:ℝ≥0∞) ≠ ∞ := by finiteness
  have he : 1+ENNReal.ofReal (m^(α*γ)) ≤ (n:ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_add zero_le_one hm', ENNReal.ofReal_one,
      ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hn
  have hu : (n:ℝ) ≤ 2 + m^(α*γ) := by
    have h : (n:ℝ) < (1+m^(α*γ))+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hpow : (n:ℝ)^(1/α) ≤ 2*(1+m^γ) := by
    refine le_trans (Real.rpow_le_rpow hpos.le hu hp) ?_
    refine le_trans (Real.rpow_add_le_add_rpow (by norm_num) hm' hp hp') ?_
    have h₂ : (2:ℝ)^(1/α) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) hp'
    rw [← Real.rpow_mul hm,show α*γ*(1/α) = γ by field_simp]
    linarith [Real.rpow_nonneg hm γ]
  have ht : (n:ℝ≥0∞)^(1/α) ≤ 2 * ENNReal.ofReal (1+m^γ) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hpos.le hp,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hpow
  refine (hv n hn0).trans ?_
  have hA := hb.trans (mul_le_mul_right he K)
  refine (add_le_add le_rfl (mul_le_mul_right hA _)).trans ?_
  rw [mul_assoc (1+K),add_mul (1:ℝ≥0∞),one_mul]
  have e : ((n:ℝ≥0∞)^(1/α)*(n:ℝ≥0∞)⁻¹)*(K*(n:ℝ≥0∞)) =
      K*(n:ℝ≥0∞)^(1/α) := by
    rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hne htop, mul_one, mul_comm]
  rw [e]
  exact add_le_add ht (mul_le_mul_right ht _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem finite_from_levels {A Z : Ω → ℝ≥0∞}
    (hA : Measurable A) (hZ : Measurable Z) (hf : ∀ᵐ w ∂P, Z w ≠ ∞)
    (he : ∀ n : ℕ, (∫⁻ w in {v | Z v ≤ n}, Z w ∂P) =
      ∫⁻ w in {v | Z v ≤ n}, A w ∂P) : ∀ᵐ w ∂P, A w ≠ ∞ := by
  have hc (n : ℕ) : ∀ᵐ w ∂P, Z w ≤ n → A w < ∞ := by
    have hs : MeasurableSet {v | Z v ≤ n} := measurableSet_le hZ measurable_const
    apply (ae_restrict_iff' hs).mp
    apply ae_lt_top hA
    rw [← he]
    apply ne_top_of_le_ne_top _ (setLIntegral_mono' (g := fun _ => (n:ℝ≥0∞)) hs (fun _ h => h))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)
  filter_upwards [hf,ae_all_iff.mpr hc] with w hw hs
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hw
  exact (hs n hn.le).ne

variable {F : Filtration ℝ≥0 m} {α γ x : ℝ} {u : Paths.Field Ω} {g : Ω → ℝ → ℝ}
    {K : ℝ≥0∞}

theorem conditional_envelopes (F : Filtration ℝ≥0 m) (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∀ᵐ w ∂P, ∀ n : ℕ, 0 < n →
      P⁻[fun v => A v ^ p | F 0] w ≤
      (n:ℝ≥0∞)^p + ((n:ℝ≥0∞)^p * (n:ℝ≥0∞)⁻¹) * P⁻[A | F 0] w := by
  apply ae_all_iff.mpr
  intro n
  by_cases h : 0 < n
  · have hd : (n:ℝ≥0∞) ≠ 0 := by positivity
    have he : (n:ℝ≥0∞) ≠ ∞ := by finiteness
    let d := (n:ℝ≥0∞)^p
    let c := d * (n:ℝ≥0∞)⁻¹
    have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp he).ne
      (ENNReal.inv_ne_top.mpr hd)
    have h₁ : (fun v => A v ^ p) ≤ᵐ[P] (fun _ => d) + c • A :=
      ae_of_all P fun v => root_envelope hp hp' hd he (A v)
    have h₂ := condLExp_mono (mΩ := F 0) h₁
    have h₃ := condLExp_add_left (mΩ := F 0) (P := P) (X := fun _ => d)
      (c • A) measurable_const.aemeasurable
    have h₄ := condLExp_smul' (mΩ := F 0) (P := P) A hc
    rw [condLExp_const (F.le 0) P d] at h₃
    filter_upwards [h₂,h₃,h₄] with w hb hx hy _
    rw [hx,Pi.add_apply,hy,Pi.smul_apply,smul_eq_mul] at hb
    exact hb
  exact ae_of_all _ fun _ h' => (h h').elim

def startPower (α γ x : ℝ) (g : Ω → ℝ → ℝ) (w : Ω) :=
  ENNReal.ofReal (heat 1 (g w) x ^ (α*γ))

private theorem measurable_one_add_start_rpow {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (f : Ξ → ℝ) (r : ℝ) (hf : Measurable[mΞ] f) :
    Measurable[mΞ] (fun w => (1 : ℝ≥0∞) + ENNReal.ofReal (f w ^ r)) := by
  have hr : Measurable[mΞ] (fun w => f w ^ r) := hf.pow_const r
  have he : Measurable[mΞ] (fun w => ENNReal.ofReal (f w ^ r)) := hr.ennreal_ofReal
  have hone : Measurable[mΞ] (fun _ : Ξ => (1 : ℝ≥0∞)) := measurable_const
  exact hone.add he

private theorem measurable_root_slice {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (f : Ξ × ℝ → ℝ) (x : ℝ)
    (hf : Measurable[mΞ.prod (borel ℝ), borel ℝ] f) :
    Measurable[mΞ, borel ℝ] (fun w => f (w,x)) := by
  have hi : Measurable[mΞ, mΞ] (fun w : Ξ => w) := measurable_id
  have hc : Measurable[mΞ, borel ℝ] (fun _ : Ξ => x) := measurable_const
  have hp : Measurable[mΞ, mΞ.prod (borel ℝ)] (fun w : Ξ => (w,x)) :=
    hi.prodMk hc
  exact Measurable.comp hf hp

private theorem measurable_heat_one_at {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (g : Ξ → ℝ → ℝ) (x : ℝ)
    (h : Measurable[mΞ.prod (borel ℝ), borel ℝ] (Function.uncurry g)) :
    Measurable[mΞ, borel ℝ] (fun w => heat 1 (g w) x) := by
  have hj : Measurable[mΞ.prod (borel ℝ), borel ℝ]
      (Function.uncurry (fun w y => heat 1 (g w) y)) :=
    random_heat_meas (m := mΞ) (g := g) (t := (1 : ℝ)) h zero_lt_one
  exact measurable_root_slice (Function.uncurry (fun w y => heat 1 (g w) y)) x hj

theorem pole_root (hu : Paths.PredictableField F.predictable u)
    (ha : 1 < α) (hg : 0 ≤ γ)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hp : ∀ᵐ w ∂P, 0 ≤ᵐ[volume] g w) (hK : K ≠ ∞)
    (hb : P⁻[poleClock α 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      K * P⁻[fun z => 1 + startPower α γ x g z | F 0] w) :
    (∀ᵐ w ∂P, clock α 0 1 (pole 1 x γ u) w ≠ ∞) ∧
    P⁻[fun z => poleClock α 1 1 x γ u z ^ (1/α) | F 0] ≤ᵐ[P] fun w =>
      ((1+K)*2) * ENNReal.ofReal (1 + heat 1 (g w) x ^ γ) := by
  have ha' := zero_lt_one.trans ha
  have hm : Measurable[F 0] (fun w => heat 1 (g w) x) :=
    @measurable_heat_one_at Ω (F 0) g x h0
  have hB : Measurable[F 0] (fun w => 1 + startPower α γ x g w) :=
    by
      unfold startPower
      exact measurable_one_add_start_rpow (mΞ := F 0) (fun w => heat 1 (g w) x) (α*γ) hm
  rw [condLExp_eq_self (F.le 0) P hB] at hb
  let A := poleClock α 1 1 x γ u
  have hmA : Measurable A := by
    dsimp only [A]
    rw [← clock_pole hu ha'.le hg]
    exact (pole_pred hu 1 x γ).clock α 0 1
  constructor
  · rw [clock_pole hu ha'.le hg]
    have hf : ∀ᵐ w ∂P, P⁻[A | F 0] w ≠ ∞ := by
      filter_upwards [hb] with w hw
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)) hw
    apply finite_from_levels hmA (measurable_condLExp' (F 0) P A) hf
    intro n
    exact setLIntegral_condLExp (F.le 0) P A
      (measurableSet_le (measurable_condLExp (F 0) P A) measurable_const)
  have h₁ := conditional_envelopes F P A (one_div_pos.mpr ha').le
    ((div_le_one ha').mpr ha.le)
  filter_upwards [hp,hb,h₁] with w hw hv he
  exact root_choose ha (heat_nonneg_start hw zero_lt_one x) hv he

variable [F.IsComplete P] [F.IsRightContinuous] {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ ℝ) {a : Index} {S : Set Point}

theorem unit_white_of_budget (W : WhiteNoise P F)
    (hu : Paths.PredictableField F.predictable u) (hg : 0 ≤ γ)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hp : ∀ᵐ w ∂P, 0 ≤ᵐ[volume] g w) (hK : K ≠ ∞)
    (hb : P⁻[poleClock 2 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      K * P⁻[fun z => 1 + startPower 2 γ x g z | F 0] w) :
    ∃ (hf : ∀ᵐ w ∂P, clock 2 0 1 (pole 1 x γ u) w ≠ ∞) (M : ℝ≥0 → Ω → ℝ),
      Walsh W b (pole_pred hu 1 x γ) hf M ∧
      P⁻[fun w => ‖M 1 w‖ₑ | F 0] ≤ᵐ[P] fun w =>
        (gaussianConstant 1 * ((1+K)*2)) * ENNReal.ofReal (1 + heat 1 (g w) x ^ γ) := by
  obtain ⟨hf,he⟩ := pole_root hu (by norm_num) hg h0 hp hK hb
  obtain ⟨M,j,hm⟩ := gaussianPole b W hu hg hf
  refine ⟨hf,M,j,?_⟩
  unfold terminalEstimate at hm
  filter_upwards [hm,he] with w hw ha
  exact (hw.trans (mul_le_mul_right ha _)).trans_eq (mul_assoc _ _ _).symm

theorem unit_jump_of_budget (D : MarkedPRM a P F) (hS : MeasurableSet S)
    (hu : Paths.PredictableField F.predictable u) (hg : 0 ≤ γ)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hp : ∀ᵐ w ∂P, 0 ≤ᵐ[volume] g w) (hK : K ≠ ∞)
    (hb : P⁻[poleClock a.val 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      K * P⁻[fun z => 1 + startPower a.val γ x g z | F 0] w) :
    ∃ M, Jump b D (pole 1 x γ u) 0 1 S M ∧
      P⁻[fun w => ‖M 1 w‖ₑ | F 0] ≤ᵐ[P] fun w =>
        (poissonConstant a 1 * ((1+K)*2)) * ENNReal.ofReal (1 + heat 1 (g w) x ^ γ) := by
  obtain ⟨hf,he⟩ := pole_root hu a.property.1 hg h0 hp hK hb
  obtain ⟨M,j,hm⟩ := jumpPole b D hS hu hg hf
  refine ⟨M,j,?_⟩
  unfold terminalEstimate at hm
  filter_upwards [hm,he] with w hw ha
  exact (hw.trans (mul_le_mul_right ha _)).trans_eq (mul_assoc _ _ _).symm

end Group13.Absorbing

#check Group13.Absorbing.pole_root
#check Group13.Absorbing.unit_white_of_budget
#check Group13.Absorbing.unit_jump_of_budget
#print axioms Group13.Absorbing.root_choose
#print axioms Group13.Absorbing.finite_from_levels
#print axioms Group13.Absorbing.pole_root
#print axioms Group13.Absorbing.unit_white_of_budget
#print axioms Group13.Absorbing.unit_jump_of_budget
