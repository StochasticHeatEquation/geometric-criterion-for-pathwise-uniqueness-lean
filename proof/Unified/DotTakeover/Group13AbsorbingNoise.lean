import Unified.DotTakeover.Group13AbsorbingUnit
import Unified.DotTakeover.Group13AbsorbingMild

/-! Fixed-pole convolution at a physical time on the given filtration.
The estimate applies to every version of the actual scalar integral.
Neither endpoint clock finiteness nor integrability of the initial
mass under the probability law is assumed. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Unified.Local17.Zoom Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Group13.Absorbing

def whiteCost (γ : ℝ) := gaussianConstant 1 *
  ((1+unitConst 2 γ (gaussianConstant (2*γ)))*2)

def jumpCost (a : Index) (γ : ℝ) := poissonConstant a 1 *
  ((1+unitConst a.val γ (poissonConstant a (a.val*γ)))*2)

theorem exp_range {α γ : ℝ} (ha : 1 < α) (hγ : 1/α ≤ γ) :
    0 ≤ γ ∧ 1 ≤ α*γ := by
  have hp := zero_lt_one.trans ha
  exact ⟨(one_div_pos.mpr hp).le.trans hγ, by rw [mul_comm]; exact (div_le_iff₀ hp).mp hγ⟩

theorem powerIndex_pos' {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2) (hg : γ < 1) :
    0 < powerIndex α γ := by
  have hp := zero_lt_one.trans ha
  have hd := sub_pos.mpr (mul_lt_of_lt_one_right hp hg)
  apply pos_of_mul_pos_left _ hd.le
  rw [Unified.Local17.Rescale.scalingBalance hp hg]
  linarith

theorem whiteCost_fin {γ : ℝ} (hγ : 1/2 ≤ γ) (hg : γ < 1) :
    whiteCost γ ≠ ∞ := by
  obtain ⟨h₀,h₁⟩ := exp_range (by norm_num) hγ
  have h := unitConst_fin (by norm_num) le_rfl h₁ h₀ hg
    (show gaussianConstant (2*γ) ≠ ∞ from ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h⟩) (by norm_num))

theorem jumpCost_fin {a : Index} {γ : ℝ} (hγ : 1/a.val ≤ γ) (hg : γ < 1) :
    jumpCost a γ ≠ ∞ := by
  obtain ⟨h₀,h₁⟩ := exp_range a.property.1 hγ
  have h := unitConst_fin a.property.1 a.property.2.le h₁ h₀ hg
    (show poissonConstant a (a.val*γ) ≠ ∞ from ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h⟩) (by norm_num))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {x γ α k : ℝ}
    {g : Ω → ℝ → ℝ} {c : ℝ≥0 → Ω → ℝ → ℝ} {u : Paths.Field Ω}
    {M N : ℝ≥0 → Ω → Conv.Space}

theorem normalize_data (hT : 0 < T) (k x : ℝ) (ha : 0 < α) (hg : 0 ≤ γ)
    (hi : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w)
    (hc : ∀ s w y, 0 ≤ c s w y)
    (hf : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (α*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    (hn : ∀ᵐ w ∂P, AbsorbedAt 1 γ (scaleStart T k x (g w)) (scaleSource T k x γ c)
      (field T k x u) w (N 1 w)) :
    (∀ᵐ w ∂P, Integrable (scaleStart T k x (g w)) ∧
      0 ≤ᵐ[volume] scaleStart T k x (g w)) ∧
    (∀ᵐ w ∂P, (∫⁻ p, Clock.power (field T k x u) (α*γ) w p ∂Clock.spaceTime 1) ≠ ∞) ∧
    (∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1, (field T k x u p.1.toNNReal w p.2 : ℝ) ≤
      heat p.1 (scaleStart T k x (g w)) p.2 + (N 1 w) p) := by
  refine ⟨hi.mono (fun _ hw => ⟨scaleStart_int hT k x hw.1,scaleStart_nonneg hT k x hw.2⟩),
    ?_, hn.mono (fun _ hw => absorbed_le γ (fun _ _ _ =>
      mul_nonneg (Real.rpow_nonneg T.coe_nonneg _) (hc _ _ _)) hw)⟩
  filter_upwards [hf] with w hw
  rw [coefficient_scale hT k x (mul_nonneg ha.le hg)]
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg ha.le hg) ENNReal.ofReal_ne_top).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw)

theorem unzoom_clock (hu : Paths.PredictableField F.predictable u)
    (hT : 0 < T) (ha : 0 < α) (hg : 0 ≤ γ) (bal : k*(α-α*γ) = (3-α)/2)
    (hf : ∀ᵐ w ∂P, clock α 0 1 (pole 1 0 γ (field T k x u)) w ≠ ∞) :
    ∀ᵐ w ∂P, clock α 0 T (pole T x γ u) w ≠ ∞ := by
  rw [clock_pole (field_predictable hT k x hu) ha.le hg] at hf
  rw [clock_pole hu ha.le hg]
  filter_upwards [hf] with w hw using (poleClock_finite_iff hT ha.le hg bal x u w).mp hw

def poleBound (P : Measure Ω) (F : Filtration ℝ≥0 m) (α γ : ℝ)
    (C : ℝ≥0∞) (g : Ω → ℝ → ℝ) (T : ℝ≥0) (x : ℝ) (Z : Ω → ℝ) : Prop :=
  P⁻[fun w => ‖Z w‖ₑ | F 0] ≤ᵐ[P] fun w =>
    C * noiseProfile (powerIndex α γ) γ T (heat T (g w) x)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
    {W₀ : WhiteNoise P F} {a : Index} {S : Set Point} {D : MarkedPRM a P F}

theorem absorbing_noise_white (hT : 0 < T) (x : ℝ)
    (hu : Paths.PredictableField F.predictable u) (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hi : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w)
    (hc : ∀ s w y, 0 ≤ c s w y)
    (hf₀ : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    {hm : ∀ᵐ w ∂P, clock 2 0 T (Conv.integrand T γ u) w ≠ ∞}
    (j : Walsh W₀ Conv.basis (Conv.integrand_pred hu T γ) hm M)
    (h : ∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w)) :
    whiteCost γ ≠ ∞ ∧
    ∃ hf : ∀ᵐ w ∂P, clock 2 0 T (pole T x γ u) w ≠ ∞,
      (∃ L, Walsh W₀ b (pole_pred hu T x γ) hf L) ∧
      ∀ L, Walsh W₀ b (pole_pred hu T x γ) hf L →
        poleBound P F 2 γ (whiteCost γ) g T x (L T) := by
  let k := powerIndex 2 γ
  have ha := (by norm_num : (0:ℝ) < 2)
  obtain ⟨hg,hj⟩ := exp_range (by norm_num : (1:ℝ) < 2) hl
  have bal : k*(2-2*γ) = (3-2)/2 := Unified.Local17.Rescale.scalingBalance ha hg'
  obtain ⟨N,jn,hn⟩ := physical_white hT x γ hu hg hg' hf₀ j h
  obtain ⟨hiz,hfz,hmz⟩ := normalize_data (N := N) hT k x ha hg hi hc hf₀ hn
  have huz := field_predictable hT k x hu
  have h0z := scaleStart_meas (F := F) (g := g) hT k x h0
  have hb := unit_clock_white huz hj hg hg' h0z hiz hfz jn hmz 0
  have hk := unitConst_fin (by norm_num : (1:ℝ) < 2) le_rfl hj hg hg'
    (show gaussianConstant (2*γ) ≠ ∞ from ENNReal.ofReal_ne_top)
  obtain ⟨huf,hue⟩ := pole_root huz (by norm_num : (1:ℝ) < 2) hg h0z (hiz.mono fun _ hw => hw.2) hk hb
  have hf := unzoom_clock hu hT ha hg bal huf
  refine ⟨whiteCost_fin hl hg',hf,walsh_exists b W₀ (pole_pred hu T x γ) hf,?_⟩
  intro L jl
  obtain ⟨L',jl',he⟩ := gaussianPole_zoom hu hg hT bal jl
  have hm' := from_maximum (T := 1) (x := 0) (U := 1) (M := L') huz ha.le hg
    (gaussian_moment jl' le_rfl)
  unfold terminalEstimate at hm'
  unfold poleBound
  apply unit_return (F := F) (g := g) (M := L T) (N := L' 1) hT k x γ
    (hi.mono fun _ hw => hw.2) he
  filter_upwards [hm',hue] with w hw hv
  exact (hw.trans (mul_le_mul_right hv _)).trans_eq (mul_assoc _ _ _).symm

theorem absorbing_noise_jump (hT : 0 < T) (x : ℝ)
    (hu : Paths.PredictableField F.predictable u) (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (h0 : Measurable[(F 0).prod (borel ℝ)] (Function.uncurry g))
    (hi : ∀ᵐ w ∂P, Integrable (g w) ∧ 0 ≤ᵐ[volume] g w)
    (hc : ∀ s w y, 0 ≤ c s w y)
    (hf₀ : ∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime T) ≠ ∞)
    (hS : MeasurableSet S)
    (j : Jump Conv.basis D (Conv.integrand T γ u) 0 T S M)
    (h : ∀ᵐ w ∂P, AbsorbedAt T γ (g w) c u w (M T w)) :
    jumpCost a γ ≠ ∞ ∧
    ∃ hf : ∀ᵐ w ∂P, clock a.val 0 T (pole T x γ u) w ≠ ∞,
      (∃ L, Jump b D (pole T x γ u) 0 T S L) ∧
      ∀ L, Jump b D (pole T x γ u) 0 T S L →
        poleBound P F a.val γ (jumpCost a γ) g T x (L T) := by
  let k := powerIndex a.val γ
  have ha := (zero_lt_one.trans a.property.1)
  obtain ⟨hg,hj⟩ := exp_range a.property.1 hl
  have bal : k*(a.val-a.val*γ) = (3-a.val)/2 := Unified.Local17.Rescale.scalingBalance ha hg'
  obtain ⟨N,jn,hn⟩ := physical_jump hT x γ hu hg hg' hS hf₀ j h
  obtain ⟨hiz,hfz,hmz⟩ := normalize_data (N := N) hT k x ha hg hi hc hf₀ hn
  have huz := field_predictable hT k x hu
  have h0z := scaleStart_meas (F := F) (g := g) hT k x h0
  have hS' := zoomBand_meas a T x hS
  have hb := unit_clock_jump huz hj hg hg' h0z hiz hfz hS' jn hmz 0
  have hk := unitConst_fin a.property.1 a.property.2.le hj hg hg'
    (show poissonConstant a (a.val*γ) ≠ ∞ from ENNReal.ofReal_ne_top)
  obtain ⟨huf,hue⟩ := pole_root huz a.property.1 hg h0z (hiz.mono fun _ hw => hw.2) hk hb
  have hf := unzoom_clock hu hT ha hg bal huf
  refine ⟨jumpCost_fin hl hg',hf,Tail.jump_exists b D (pole_pred hu T x γ) hS hf,?_⟩
  intro L jl
  obtain ⟨L',jl',he⟩ := jumpPole_zoom hS hu hg hT bal hf jl
  have hm' := from_maximum (T := 1) (x := 0) (U := 1) (M := L') huz ha.le hg
    (ambient_moment jl' (pole_pred huz 1 0 γ) hS' le_rfl a.property.1)
  unfold terminalEstimate at hm'
  unfold poleBound
  apply unit_return (F := F) (g := g) (M := L T) (N := L' 1) hT k x γ
    (hi.mono fun _ hw => hw.2) (he.mono fun _ hw => by simpa only [mul_one] using hw 1)
  filter_upwards [hm',hue] with w hw hv
  exact (hw.trans (mul_le_mul_right hv _)).trans_eq (mul_assoc _ _ _).symm

end Group13.Absorbing

#check Group13.Absorbing.absorbing_noise_white
#check Group13.Absorbing.absorbing_noise_jump
#print axioms Group13.Absorbing.whiteCost_fin
#print axioms Group13.Absorbing.jumpCost_fin
#print axioms Group13.Absorbing.normalize_data
#print axioms Group13.Absorbing.absorbing_noise_white
#print axioms Group13.Absorbing.absorbing_noise_jump
