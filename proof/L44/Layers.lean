import L44.Budget

/-! Localized data and a quantitative bound, including the layer k = 0.
Both domains use the same event and the same stopping time. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

open Classical in
def trim (E : Set Ω) (ξ : Law Ω) : Law Ω := E.indicator ξ

omit [IsProbabilityMeasure P] in
theorem layer_start {E : Set Ω} (hE : MeasurableSet[F 0] E)
    (hx : Measurable[F 0] ξ) : Measurable[F 0] (trim E ξ) := hx.indicator hE

omit m [IsProbabilityMeasure P] in
theorem trim_bound {E : Set Ω} {k : ℕ}
    (h : ∀ ω ∈ E, ((ξ ω).mass : ℝ) ≤ k) (ω : Ω) :
    ((trim E ξ ω).mass : ℝ) ≤ k := by
  classical
  by_cases e : ω ∈ E
  · rw [trim,indicator_of_mem e]
    exact h ω e
  simp [trim,e]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem layer_data (data : PairData F P I T ξ ν q r) (k : ℕ) :
    let E := safe ξ ν k
    let σ := common T ξ ν r k
    PairData F P I T (trim E ξ) (trim E ν) (clip σ q) (clip σ r) := by
  classical
  intro E σ
  have hE := safe_meas data.x data.y k
  have hσ := common_stop data k
  refine ⟨layer_start hE data.x,layer_start hE data.y,?_,?_,
    clip_density hσ data.left,clip_density hσ data.right,
    clip_square σ data.sqLeft,clip_square σ data.sqRight,?_⟩
  · filter_upwards [data.start] with ω h
    by_cases e : ω ∈ E
    · rw [trim,trim,indicator_of_mem e,indicator_of_mem e]
      exact h
    simp [trim,e]
  · filter_upwards [data.support] with ω h
    by_cases e : ω ∈ E
    · rw [trim,indicator_of_mem e]
      exact h
    simp [trim,e]
  filter_upwards [data.source] with ω h
  filter_upwards [h] with p e
  by_cases ht : p.1 ≤ σ ω
  · simpa only [clip,ite_eq_left ht] using e
  simp [clip,ht]

def Limited (P : Measure Ω) (T : ℝ≥0) (k : ℕ) (ξ : Law Ω) (q : Emission Ω) : Prop :=
  (∀ ω, ((ξ ω).mass : ℝ) ≤ k) ∧
  MemLp (fun ω => ((ξ ω).mass : ℝ)) 2 P ∧
  MemLp (fun ω => ∫ p, q (ω,p) ∂box T univ) 2 P ∧
  ∀ᵐ ω ∂P, (∫⁻ p, ‖fee (q (ω,p))‖ₑ ∂box T univ) ≤ k

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem limited_of_charge {k : ℕ} (hx : Measurable[F 0] ξ)
    (hb' : ∀ ω, ((ξ ω).mass : ℝ) ≤ k) (hq : Density F P T q)
    (h : ∀ᵐ ω ∂P, (∫⁻ p, ‖fee (q (ω,p))‖ₑ ∂box T univ) ≤ k) :
    Limited P T k ξ q := by
  refine ⟨hb',?_,?_,h⟩
  · apply MemLp.of_bound (Clock.measurable_mass.comp (hx.mono (F.le 0)
      le_rfl)).aestronglyMeasurable (k:ℝ)
    filter_upwards with ω
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact hb' ω
  apply MemLp.of_bound hq.meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (k:ℝ)
  filter_upwards [h] with ω hw
  have e : ‖∫ p, q (ω,p) ∂box T univ‖ₑ ≤ (k : ℝ≥0∞) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono ?_).trans hw)
    intro p
    simp only [Real.eNorm_eq_ofReal_abs,fee]
    apply ENNReal.ofReal_le_ofReal
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _)
  rwa [← ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k),ofReal_norm,ENNReal.ofReal_natCast]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem layer_cost {σ : Ω → ℝ≥0} {k : ℕ}
    (ht : ∀ ω, spend T r (σ ω) ω ≤ k)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ q (ω,p) ∧ q (ω,p) ≤ r (ω,p)) :
    ∀ᵐ ω ∂P, (∫⁻ p, ‖fee (clip σ q (ω,p))‖ₑ ∂box T univ) ≤ k := by
  filter_upwards [ho] with ω hw
  refine le_trans ?_ (ht ω)
  rw [spend,← lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
  apply lintegral_mono_ae
  filter_upwards [hw] with p h
  by_cases hp : p.1 ≤ σ ω
  · rw [indicator_of_mem (show p ∈ {p : ℝ≥0 × ℝ | p.1 ≤ σ ω} from hp),clip,ite_eq_left hp]
    simp only [Real.eNorm_eq_ofReal_abs,fee]
    have hr := h.1.trans h.2
    rw [abs_of_nonneg h.1,abs_of_nonneg hr,abs_of_nonneg (add_nonneg h.1 (sq_nonneg _)),
      abs_of_nonneg (add_nonneg hr (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (add_le_add h.2 (pow_le_pow_left₀ h.1 h.2 2))
  simp [clip,hp,fee]

theorem bounded_pair (data : PairData F P I T ξ ν q r) (k : ℕ) :
    let E := safe ξ ν k
    let σ := common T ξ ν r k
    Limited P T k (trim E ξ) (clip σ q) ∧ Limited P T k (trim E ν) (clip σ r) := by
  intro E σ
  have d := layer_data data k
  have h := common_budget T ξ ν r k
  refine ⟨limited_of_charge d.x (trim_bound (fun _ he => he.1)) d.left (layer_cost h ?_),
    limited_of_charge d.y (trim_bound (fun _ he => he.2)) d.right (layer_cost h ?_)⟩
  · exact data.source.mono fun _ hw => hw.mono fun _ e => ⟨e.1,e.2.1⟩
  exact data.source.mono fun _ hw => hw.mono fun _ e => ⟨e.1.trans e.2.1,le_rfl⟩

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] m in
theorem clip_read {σ : Ω → ℝ≥0} {ω : Ω} (ht : S ≤ σ ω)
    (f : ℝ≥0 × ℝ → ℝ) (q : Emission Ω) :
    sourceRead S f (clip σ q) ω = sourceRead S f q ω := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)]
    with p hp
  rw [clip,ite_eq_left (hp.1.2.trans ht)]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] m in
theorem input_equal (I : ℝ × ℝ) (T S : ℝ≥0) (ξ ν : Law Ω) (r : Emission Ω) (k : ℕ)
    (z : Law Ω) (s : Emission Ω) :
    let E := safe ξ ν k
    let σ := common T ξ ν r k
    let V := openInterval I
    ∀ᵐ p ∂Clock.spaceTime S, ∀ ω, p.1.toNNReal ≤ σ ω →
      ((V.initial Wiener (trim E z) + V.source Wiener (clip σ s)) ω p =
        (V.initial Wiener z + V.source Wiener s) ω p) ∧
      ((startFlow (trim E z) + sourceFlow (clip σ s)) ω p =
        (startFlow z + sourceFlow s) ω p) := by
  classical
  intro E σ V
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp ω h
  have he : ω ∈ E := by
    by_contra hn
    have hz : σ ω = 0 := by simp only [σ,common,ite_eq_right (show ω ∉ safe ξ ν k from hn)]
    exact (Real.toNNReal_pos.mpr hp.1).not_ge (h.trans hz.le)
  have hx : trim E z ω = z ω := indicator_of_mem he _
  simp only [Pi.add_apply,Theory10.Window.initial,startFlow,hx]
  constructor
  · congr 1
    unfold Theory10.Window.source
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with y hy
    rw [clip,ite_eq_left (hy.1.2.trans h)]
  congr 1
  unfold sourceFlow
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with y hy
  rw [clip,ite_eq_left (hy.1.2.trans h)]

end Unified.DotTakeover.L44
