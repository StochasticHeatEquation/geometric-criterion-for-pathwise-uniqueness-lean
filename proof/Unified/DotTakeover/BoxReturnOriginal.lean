import Unified.DotTakeover.BoxSpectralBridge
import Unified.DotTakeover.Zoom.Interior

/-!
Box return, v8.  The spectral witness is used only via the clauses below.
In particular the four upper estimates come from D = 128.  Constants may
even depend on the pair of exponents.  The tail is a separate original input.
The law is the actual power law, including its absorbing zero state.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.DotTakeover.BoxTail
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxReturnOriginal

universe v
variable {K : Law} {α γ ρ k : ℝ} {F : FM → ℝ}

/-- Projection of the wider bound of the spectral proposition at D = 128. -/
def Wider128 (K : Law) (k ρ : ℝ) : Prop :=
  ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
    ∃ C : ℝ, ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM,
      readQ K focus k b (auxiliary l m) μ ≤ C * b^ρ * (wide μ + auxiliary l m μ)

/-- The clauses used from one and the same witness.  The LUB on nonzero
states is the weighted normalization, with absolute value harmless by sign. -/
structure SpectralClauses (K : Law) (k ρ : ℝ) (F : FM → ℝ) : Prop where
  measurable : Measurable F
  zero : F 0 = 0
  nonneg : ∀ μ, 0 ≤ F μ
  norm : HasWeightedNorm Physical.V (fun x => F x.val) 1
  positive : ∀ A : ℝ, 0 < A → (Kbox A).Nonempty → 0 < sInf (F '' Kbox A)
  eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM, readQ K focus k b F μ = b^ρ * F μ
  wider : Wider128 K k ρ

/-- Literal off-box tail on positive radii. -/
def Tail (F : FM → ℝ) : Prop :=
  ∃ e : ℝ → ℝ, AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ L : ℝ, 0 < L → ∀ μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ

theorem heat_of_actual (a : actualLaw.{v} K α γ) :
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K b μ :=
  fun b hb μ => ((actual_states a).1 μ).heat b hb

theorem SpectralClauses.bounds (s : SpectralClauses K k ρ F) :
    ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ :=
  norm_bound_from_spectral s.zero s.nonneg s.norm

theorem SpectralClauses.eigenRead (s : SpectralClauses K k ρ F)
    (a : actualLaw.{v} K α γ) : EigenRead K k ρ F :=
  eigen_from_spectral (heat_of_actual a) s.measurable s.bounds s.eigen

theorem wider_read (a : actualLaw.{v} K α γ) (w : Wider128 K k ρ) :
    WiderRead K k ρ := by
  intro l hl m hm
  obtain ⟨C,h⟩ := w l hl m hm
  refine ⟨|C|,abs_nonneg _,fun b hb μ => ?_⟩
  refine ⟨weight_integrable hl hm hb.1 (heat_of_actual a b hb μ),?_⟩
  rw [full_read (auxiliary_meas l m)]
  exact (h b hb μ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hb.1.le _))
    (add_nonneg (wide_nonneg μ) (auxiliary_nonneg _ _ μ)))

/-- The central pair already supplies the main bound. -/
theorem main_read (w : WiderRead K k ρ) : MainRead K k ρ := by
  obtain ⟨C,hC,h⟩ := w (1/4) (by constructor <;> norm_num) 8 (by constructor <;> norm_num)
  refine ⟨2*C,by positivity,fun b hb μ => ?_⟩
  obtain ⟨i,p⟩ := h b hb μ
  refine ⟨i,p.trans ?_⟩
  change C * b^ρ * (wide μ + wide μ) ≤ 2*C * b^ρ * wide μ
  exact le_of_eq (by ring)

theorem box_inf_le (s : SpectralClauses K k ρ F) {A : ℝ} {μ : FM} (hμ : μ ∈ Kbox A) :
    sInf (F '' Kbox A) ≤ F μ := by
  have h : BddBelow (F '' Kbox A) := by
    refine ⟨0,?_⟩
    rintro _ ⟨ν,_,rfl⟩
    exact s.nonneg ν
  exact csInf_le h ⟨μ,hμ,rfl⟩

/-- A single integrable majorant keeps both pieces on the full state space.
The indicator uses the actual finite-measure box, including its boundary. -/
theorem majorant {L e : ℝ} (he : 0 ≤ e)
    (hf : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (tail : ∀ μ : FM, (Kbox L)ᶜ.indicator F μ ≤ e * W μ) (μ : FM) :
    F μ ≤ L^(1/4:ℝ) * (Kbox L).indicator (fun _ => (1:ℝ)) μ + e * W μ := by
  by_cases h : μ ∈ Kbox L
  · rw [indicator_of_mem h,mul_one]
    exact ((hf μ).2.trans (wide_upper h.2)).trans
      (le_add_of_nonneg_right (mul_nonneg he (W_nonneg μ)))
  rw [indicator_of_notMem h,mul_zero,zero_add]
  simpa only [indicator_of_mem (show μ ∈ (Kbox L)ᶜ from h)] using tail μ

theorem integrated_majorant [∀ t, IsMarkovKernel (K t)] {b L e : ℝ} {μ : FM}
    (he : 0 ≤ e) (hf : ∀ ν, 0 ≤ F ν ∧ F ν ≤ wide ν)
    (tail : ∀ ν : FM, (Kbox L)ᶜ.indicator F ν ≤ e * W ν)
    (iF : Integrable F (full K k b μ)) (iW : Integrable W (full K k b μ)) :
    act (full K k b) F μ ≤
      L^(1/4:ℝ) * readQ K focus k b ((Kbox L).indicator (fun _ => (1:ℝ))) μ +
        e * act (full K k b) W μ := by
  let Q := full K k b μ
  let : IsProbabilityMeasure Q := BoxTail.full_markov K k b μ
  let f := (Kbox L).indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator (Kbox_meas L)
  have i : Integrable f Q := (integrable_const _).indicator (Kbox_meas L)
  rw [← full_read mf]
  unfold act
  rw [← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) (iW.const_mul _)]
  exact integral_mono iF ((i.const_mul _).add (iW.const_mul _)) (majorant he hf tail)

/-- Both constants are fixed before the scale and the initial state.
We can choose the output box to contain the entire input box. -/
theorem pointwise (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (tail : Tail F)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    ∃ L c : ℝ, A ≤ L ∧ 0 < c ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ ∈ Kbox A,
      c * b^ρ ≤ readQ K focus (powerIndex α γ) b ((Kbox L).indicator fun _ => (1:ℝ)) μ := by
  let : ∀ t, IsMarkovKernel (K t) := SHEUnified.ZoomAccess.actual_markov a
  let d := sInf (F '' Kbox A)
  have hd : 0 < d := s.positive A hA ne
  have w := wider_read a s.wider
  obtain ⟨C,hC,bound⟩ := W_return_bound (main_read w) w hA
  obtain ⟨e,mono,lim,off⟩ := tail
  obtain ⟨L,hAL,hsmall⟩ := ((eventually_ge_atTop A).and
    (lim.eventually (gt_mem_nhds (show 0 < d / (2*C) by positivity)))).exists
  have hL := hA.trans_le hAL
  have he : 0 ≤ e L := by
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop L] with M hM
    exact mono hL (hL.trans_le hM) hM
  have heC : e L * C ≤ d / 2 := by
    have ht := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hsmall
    linarith only [ht]
  let B := L^(1/4:ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos hL _
  refine ⟨L,d/(2*B),hAL,by positivity,fun b hb μ hμ => ?_⟩
  have hpow := Real.rpow_nonneg hb.1.le ρ
  obtain ⟨iF,hF⟩ := s.eigenRead a b hb μ
  obtain ⟨iW,hW⟩ := bound b hb μ hμ
  have low : b^ρ * d ≤ b^ρ * F μ := mul_le_mul_of_nonneg_left (box_inf_le s hμ) hpow
  have high := integrated_majorant he s.bounds (off L hL) iF iW
  rw [hF] at high
  have error := (mul_le_mul_of_nonneg_left hW he).trans
    ((mul_assoc (e L) C (b^ρ)).symm.le.trans (mul_le_mul_of_nonneg_right heC hpow))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*B)]
  unfold B
  linarith only [low,high,error]

/-- The literal infimum on the true finite-measure box. -/
theorem box_return_of_tail (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (tail : Tail F)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧ ∀ b ∈ Ioc (0:ℝ) 1,
      cA * b^ρ ≤ sInf ((fun μ => readQ K focus (powerIndex α γ) b
        ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  obtain ⟨L,c,hL,hc,lo⟩ := pointwise a s tail hA ne
  refine ⟨L,c,hA.trans_le hL,hc,fun b hb => le_csInf (ne.image _) ?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  exact lo b hb μ hμ

theorem wide_return (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (tail : Tail F) :
    Unified.DotTakeover.Zoom.WideReturn K (powerIndex α γ) ρ :=
  fun hA ne => box_return_of_tail a s tail hA ne

open SHEUnified.R5B (S levelMetric finite vague_uniform_metric_transfer vague_level_metric_equiv)

/-- Use the compactification of the Y₁₂₈ level.  The set of finite measures
itself need not be closed in that space. -/
def toLevel (A : ℝ) (μ : ↥(Kbox A)) : S A := finite A ⟨μ.val,μ.property.2⟩

theorem compact_box_minimum (s : SpectralClauses K k ρ F)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) (G : S A → ℝ)
    (cont : let _ := levelMetric A; Continuous G)
    (ext : ∀ μ : ↥(Kbox A), G (toLevel A μ) = F μ.val) :
    let _ := levelMetric A
    IsCompact (closure (range (toLevel A))) ∧
      ∃ x ∈ closure (range (toLevel A)), IsMinOn G (closure (range (toLevel A))) x ∧
        G x = sInf (F '' Kbox A) ∧ 0 < G x := by
  let _ := levelMetric A
  let _ := (vague_uniform_metric_transfer (vague_level_metric_equiv A)).1
  have hg : Continuous G := cont
  have hc : IsCompact (closure (range (toLevel A))) := isClosed_closure.isCompact
  have nc : (closure (range (toLevel A))).Nonempty := by
    obtain ⟨μ,hμ⟩ := ne
    exact ⟨_,subset_closure (mem_range_self (f:=toLevel A) ⟨μ,hμ⟩)⟩
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn nc hg.continuousOn
  have hlow : closure (range (toLevel A)) ⊆ {y | sInf (F '' Kbox A) ≤ G y} := by
    apply closure_minimal _ (isClosed_le continuous_const hg)
    rintro _ ⟨μ,rfl⟩
    change sInf (F '' Kbox A) ≤ G (toLevel A μ)
    rw [ext μ]
    exact box_inf_le s μ.property
  have lo : sInf (F '' Kbox A) ≤ G x := hlow hx
  refine ⟨hc,x,hx,hmin,le_antisymm ?_ lo,(s.positive A hA ne).trans_le lo⟩
  refine le_csInf (ne.image _) ?_
  rintro _ ⟨μ,hμ,rfl⟩
  exact (hmin (subset_closure (mem_range_self (f:=toLevel A) ⟨μ,hμ⟩))).trans_eq
    (ext ⟨μ,hμ⟩)

end Unified.DotTakeover.BoxReturnOriginal
