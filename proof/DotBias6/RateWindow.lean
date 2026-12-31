import DotBias6.MassWindow
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : Set Ω}
  [F.IsComplete P] [F.IsRightContinuous]


theorem rate_tail_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : (1-q) * (c₁ a/2) < fracRate a q) (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(1-q)*z)) * Q B := by
  intro R Z Q L K
  let X' := readPath T X
  let Y' := readPath T Y
  let R' := relative A ξ γ X' Y' (readField T u) (readField T v)
  let M' := fun r ω => massDifference X' Y' ω r
  let Z' := ratio X' Y' d
  have hz : Z' = pinAt Z T := rfl
  have hQ : Bias.law P Z' T = Q := pinAt_law P Z T
  have g := read_input ha hA hξ hγ hx hy ho
  have hm : Martingale Z' F P := by
    have heq : Z' = d⁻¹ • M' := by
      funext r ω
      simp only [Z',M',ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [heq]
    exact g.mart.smul _
  have hdis : Dissipates F P (powerMass M' q) (fracCost a q R') :=
    fun _ _ h _ hB => fraction_balance_of_input g hq hq' h hB
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hclk := (read_clock hx hy T).filter_mono hac.ae_le
  have hs := hst.trans ht
  have hg : ∀ᵐ ω ∂Bias.law P Z' T, 0 < M' s ω ∧ 0 < M' t ω ∧
      amplitudeClock a R' 0 t ω < ∞ := by
    rw [hQ]
    filter_upwards [(mass_bias_on_window ha hA hξ hγ hx hy ho hd he).2.1,
      marked_amplitude_finite_on_window ha hA hξ hγ hx hy ho hd he,hclk] with ω hp hf hc
    obtain ⟨b,hb',hl⟩ := hp
    have e (r : ℝ≥0) (h : r ≤ T) : M' r ω = massDifference X Y ω r := by
      simp only [M',X',Y',massDifference,readPath,min_eq_left h]
    have e' : amplitudeClock a R' 0 t ω = amplitudeClock a R 0 t ω := hc t ht
    rw [e s hs,e t ht,e']
    exact ⟨hb'.trans_le (hl _ hs).1,hb'.trans_le (hl _ ht).1,
      (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hf⟩
  have h := tail_transfer (R := R') (M := M') hq hq' hr hd (fun r => (g.mart.1 r).measurable)
    g.nonneg hm g.pred hdis hst ht hb z hg
  change Bias.law P Z' T (B ∩ {ω | z < -(driftCorrected a Z' R' t ω - driftCorrected a Z' R' s ω)
      - (c₁ a/2)*((amplitudeClock a R' 0 t ω).toReal - (amplitudeClock a R' 0 s ω).toReal)}) ≤
      ENNReal.ofReal (exp (-(1-q)*z)) * Bias.law P Z' T B at h
  rw [hQ] at h
  refine le_trans (measure_mono_ae ?_) h
  filter_upwards [hclk] with ω hc
  have e (r : ℝ≥0) (h : r ≤ T) : amplitudeClock a R' 0 r ω = amplitudeClock a R 0 r ω := hc r h
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq,L,K,driftCorrected,hz,pinAt_eq ht,pinAt_eq hs,
    e s hs,e t ht]
  exact id

theorem marked_source_tail_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) (z : ℝ) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(c₁ a/c₂ a)*z)) * Q B := by
  intro R Z Q L K
  let c := c₁ a / c₂ a
  have h₂ := (log_constants a).1.trans_le (log_constants a).2
  have hc : 0 < c := div_pos (log_constants a).1 h₂
  have hc₁ : c ≤ 1 := (div_le_one h₂).mpr (log_constants a).2
  have hf : Continuous (fun η : ℝ => exp (-η*z)) := by fun_prop
  have hl := ENNReal.tendsto_ofReal ((hf.tendsto c).mono_left
    (nhdsWithin_le_nhds (s := Iio c)))
  refine ge_of_tendsto (ENNReal.Tendsto.mul_const (b := Q B) hl
    (Or.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')) ?_
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds]
    with η hη hη₀
  have hη₁ : η < 1 := lt_of_lt_of_le hη hc₁
  have hp := mul_lt_mul_of_pos_left ((lt_div_iff₀ h₂).mp (show η < c from hη))
    (show 0 < η from hη₀)
  have hq : 0 < 1-η := sub_pos.mpr hη₁
  have hq' : 1-η < 1 := sub_lt_self _ hη₀
  have hr : (1-(1-η)) * (c₁ a/2) < fracRate a (1-η) :=
    lt_of_lt_of_le (by linarith) (sharp_rate a hq hq')
  have h := rate_tail_on_window ha hA hξ hγ hx hy ho hd he hst ht hb hq hq' hr z
  rw [show 1-(1-η) = η by ring] at h
  exact h

#print axioms rate_tail_on_window
#print axioms marked_source_tail_on_window
end DotBias6
