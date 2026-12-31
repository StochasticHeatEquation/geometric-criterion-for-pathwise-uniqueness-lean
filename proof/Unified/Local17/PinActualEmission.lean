/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Emission.lean. -/
import Unified.Local17.PinActualAtom
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Conditional G17Closed.Weighted
open scoped ENNReal NNReal Topology Unified.Conv
noncomputable section
namespace G17Closed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {a γ r x : ℝ} {n : ℕ} {L : Conv.Space →L[ℝ] Output}

def clip {E : Type*} [Zero E] (τ : Ω → WithTop ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω then H s ω y else 0

def arrival (a γ r x : ℝ) (u : Paths.Field Ω) (n : ℕ) (L : Conv.Space →L[ℝ] Output) :=
  clip (gate a (a*γ) x r (scaling a γ) u n)
    (fun s ω y => L (Conv.integrand r.toNNReal γ u s ω y))

theorem arrival_pred [F.IsRightContinuous] (hu : Paths.PredictableField F.predictable u)
    (hr : 0 < r) (a γ x : ℝ) (n : ℕ) (L : Conv.Space →L[ℝ] Output) :
    Tail.Pred F (arrival a γ r x u n L) := by
  have hs := gate_stop (a:=a) (j:=a*γ) (x:=x) (k:=scaling a γ) (n:=n) hu hr
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := (Conv.integrand_pred hu r.toNNReal γ).comp L.continuous.measurable
  exact Measurable.ite (measurable_fst (β:=ℝ) (predictable_stochasticInterval hs)) hm measurable_const

theorem arrival_energy [F.IsRightContinuous] (hu : Paths.PredictableField F.predictable u)
    (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1) (hr : 0 < r)
    (hL : Reads r (scaling a γ) x (endCut n) L) (ω : Ω) :
    Tail.clock a 0 r.toNNReal (arrival a γ r x u n L) ω ≤
      emission a (a*γ) x (row u r (scaling a γ) ω) n := by
  let H := arrival a γ r x u n L
  let f := fun p : ℝ × ℝ => ‖H p.1.toNNReal ω p.2‖ₑ ^ a
  have hf : Measurable f := (((arrival_pred hu hr a γ x n L).meas.comp
    ((measurable_const (a:=ω)).prodMk measurable_id)).eNorm).pow_const _
  have he : Tail.clock a 0 r.toNNReal H ω = ∫⁻ p, f p ∂boxMeasure r := by
    unfold boxMeasure Tail.clock
    rw [NNReal.coe_zero,Real.coe_toNNReal _ hr.le,lintegral_prod _ hf.aemeasurable]
  let U := row u r (scaling a γ) ω
  have hm : MeasurableSet (active a (a*γ) x U n) := by
    apply MeasurableSet.iUnion
    intro q
    exact (measurableSet_lt measurable_fst measurable_const).inter (MeasurableSet.const _)
  have ha0 := zero_lt_one.trans ha
  rw [he,scale_integral hr hf,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),emission,← lintegral_indicator hm]
  have hp : ∀ᵐ p ∂unitBox, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  apply lintegral_mono_ae
  filter_upwards [hp,gate_ae (a:=a) (j:=a*γ) (x:=x) (u:=u) (k:=scaling a γ) (n:=n) hr ω]
    with z hz hgate
  dsimp only [f,H,arrival,clip,dilate,Prod.map]
  split_ifs with hgated
  · rw [indicator_of_mem (hgate hgated.2)]
    apply (mul_le_mul_right (ENNReal.rpow_le_rpow (weighted_size hr hL γ u ω z hz) ha0.le) _).trans
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le,mul_left_comm, size_cost ha hg hg' hr x u ω z hz.2]
  · simp [ENNReal.zero_rpow_of_pos ha0]

theorem arrival_finite [F.IsRightContinuous] (hu : Paths.PredictableField F.predictable u)
    (ha : 1 < a) (hg : 0 < γ) (hg' : γ < 1) (hr : 0 < r)
    (hL : Reads r (scaling a γ) x (endCut n) L) (ω : Ω) :
    Tail.clock a 0 r.toNNReal (arrival a γ r x u n L) ω ≠ ∞ := by
  have ha0 := zero_lt_one.trans ha
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha0.le bridgeC_finite)
    (ENNReal.natCast_ne_top n)) ((arrival_energy hu ha hg hg' hr hL ω).trans
      ((emission_le ha0 _ _ _ _).trans (mul_le_mul_right (stopped_le _ _ _ _ _) _)))

variable {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ Output} {W : WhiteNoise P F}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F} {q : ℝ} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ → Output} {M : ℝ≥0 → Ω → Output}
    {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞} {A : Ω → ℝ≥0∞}

theorem white_emission (j : Tail.Walsh W b hH hf M) (hq : 1 ≤ q)
    (he : ∀ ω, Tail.clock 2 0 T H ω ≤ A ω) :
    WindowInputs P {univ} (Tail.maximum 0 T M) A 2 q (whiteC q) := by
  refine .gaussian hq (whiteC_ne q) {(Tail.maximum 0 T M,A)} ?_ ?_
  · rintro _ rfl
    have hm := j.gaussian_maximal_clock (G:=univ) MeasurableSet.univ hq
    rw [Measure.restrict_univ] at hm
    exact hm.trans (mul_le_mul_right (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (he ω) (by linarith : 0 ≤ q/2)) _)
  · rintro _ rfl
    exact ⟨_,rfl,by simp,by simp⟩

theorem jump_emission (j : Tail.Jump b D H 0 T univ M)
    (hp : Tail.Pred F H) (hq : 1 ≤ q) (hlt : q < α.val)
    (he : ∀ ω, Tail.clock α.val 0 T H ω ≤ A ω) :
    WindowInputs P {univ} (Tail.maximum 0 T M) A α.val q (jumpC α q) := by
  refine .stable α.property.2 hq hlt (Stable.finiteConstant_lt_top α).ne ?_
  rintro _ rfl l hl
  rw [inter_comm]
  apply (j.stable_clock_tail hp MeasurableSet.univ MeasurableSet.univ hl).trans
  exact mul_le_mul_right (lintegral_mono fun ω => min_le_min le_rfl
    (ENNReal.div_le_div_right (he ω) _)) _
end G17Closed.Actual
