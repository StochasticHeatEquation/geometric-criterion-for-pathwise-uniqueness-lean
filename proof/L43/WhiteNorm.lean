import L43.WhiteCore

/-! A bounded pointwise sequence of Borel tests on the actual spatial
kernel. Localize the predictable field, with no expectation of its
energy assumed before that localization. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}

abbrev input (hO : ValidDomain O) (b u : ScalarField Ω) (t : ℝ≥0) (f : ℝ → ℝ) :=
  testField (spatialDomain O) (analyticRows O hO) f t b u

abbrev piece (hO : ValidDomain O) (b u : ScalarField Ω) (t : ℝ≥0) (σ : Ω → ℝ≥0) (f : ℝ → ℝ) :=
  part σ t (spatialDomain O) (analyticRows O hO) f b u

omit [IsProbabilityMeasure P] in
theorem piece_mem (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (hu : FieldL2 P F T u) (hs : IsStoppingTime F (liftTime σ)) (t : ℝ≥0) (hf : BTest f) :
    FieldL2 P F T (piece hO b u t σ f) := by
  obtain ⟨hm,_,hm'⟩ := hf
  exact part_mem (analyticRows_dom O hO) (spatialDomain_meas O) hm hm' hb hu hs t

omit [IsProbabilityMeasure P] in
theorem piece_regular (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (σ : Ω → ℝ≥0) (u : ScalarField Ω) (t s : ℝ≥0) (ω : Ω) (y : ℝ) :
    RegularRead (fun f => piece hO b u t σ f s ω y) := by
  simp only [piece,part,stopField,scalar_row hO hb]
  split
  · exact ((kernel O t).row (s,y)).times _
  exact zero_regular

omit [IsProbabilityMeasure P] in
theorem piece_bound (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (σ : Ω → ℝ≥0) (u : ScalarField Ω) (t s : ℝ≥0) (ω : Ω) (y : ℝ)
    (hf : ∀ z, ‖f z‖ ≤ M) :
    ‖piece hO b u t σ f s ω y‖ ≤ (M*L) * ‖diffAt σ u 0 s ω y‖ := by
  have hm := (norm_nonneg _).trans (hf 0)
  unfold piece part stopField
  split
  · rename_i hs
    have h : (s : WithTop ℝ≥0) ≤ liftTime σ ω :=
      hs.2.trans (WithTop.coe_le_coe.mpr (min_le_left ..))
    simp only [diffAt,ite_eq_left h,sub_zero,testField,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (test_bound (analyticRows_dom O hO) (spatialDomain_meas O) hf t s y)
        (hb.bound _ _ _) (norm_nonneg _) hm) (norm_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (mul_nonneg hm hb.nonneg) (norm_nonneg _)

omit [IsProbabilityMeasure P] in
theorem piece_limit (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (hu : FieldL2 P F T u) (hs : IsStoppingTime F (liftTime σ))
    (hfin : energy P T 1 (diffAt σ u 0) ≠ ∞) (t : ℝ≥0)
    {fs : ℕ → ℝ → ℝ} (h : BP fs f M) :
    Tendsto (fun k => Terminal.sq P T
      (piece hO b u t σ (fs k) - piece hO b u t σ f)) atTop (𝓝 0) := by
  let x := diffAt σ u 0
  let z := fun k => piece hO b u t σ (fs k) - piece hO b u t σ f
  have hx := (hu.stopped (zero_field _ _ _) hs).pred
  have hz (k) : PredictableField F (z k) :=
    ((piece_mem hO hb hu hs t ⟨h.meas k,M,h.bound k⟩).sub
      (piece_mem hO hb hu hs t ⟨h.target,M,h.upper⟩)).pred
  have hX : Terminal.sq P T x ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r:=Real.exp (1*T))) hfin) ?_
    rw [energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => cost_lower T (slice x ω) one_pos
  let C := M*L+M*L
  have hM := (norm_nonneg _).trans (h.upper 0)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hM hb.nonneg) (mul_nonneg hM hb.nonneg)
  let ρ := P.prod (Clock.spaceTime T)
  let dom := fun p : Ω × Plane => ENNReal.ofReal C ^ 2 * ‖slice x p.1 p.2‖ₑ ^ 2
  have hd : (∫⁻ p, dom p ∂ρ) ≠ ∞ := by
    unfold dom ρ
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),← Borel.sq_prod T hx]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hX
  have hle (k) : (fun p : Ω × Plane => ‖slice (z k) p.1 p.2‖ₑ ^ 2) ≤ᵐ[ρ] dom := by
    filter_upwards with p
    unfold dom
    rw [← mul_pow]
    apply pow_le_pow_left₀ zero_le
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    simp only [z,x,slice,Pi.sub_apply,C,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (piece_bound hO hb σ u t _ _ _ (h.bound k)) (piece_bound hO hb σ u t _ _ _ h.upper))
  have hl : ∀ᵐ p ∂ρ, Tendsto (fun k => ‖slice (z k) p.1 p.2‖ₑ ^ 2) atTop (𝓝 0) := by
    filter_upwards with p
    have he := (piece_regular hO hb σ u t p.2.1.toNNReal p.1 p.2.2).limit h
    have hz' : Tendsto (fun k => slice (z k) p.1 p.2) atTop (𝓝 0) := by
      simpa only [slice,z,Pi.sub_apply,sub_self] using he.sub_const (piece hO b u t σ f p.2.1.toNNReal p.1 p.2.2)
    simpa using ENNReal.Tendsto.pow (n:=2) hz'.eNorm
  have hlim := tendsto_lintegral_of_dominated_convergence (μ:=ρ)
    (F:=fun k p => ‖slice (z k) p.1 p.2‖ₑ ^ 2) (f:=fun _ => (0:ℝ≥0∞)) dom
    (fun k => (Tail.Pred.meas (H:=z k) (hz k)).eNorm.pow_const _) hle hd hl
  rw [lintegral_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun k => (Borel.sq_prod T (hz k)).symm)

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.piece_limit
