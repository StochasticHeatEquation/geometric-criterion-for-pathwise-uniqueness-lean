import Unified.Local16.LogComp
import Unified.Local16.StoppedMass

/-! Localize the actual log jump sum under the biased law. The stop
includes the crossing atom. No second moment of the unweighted mass is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
  Unified.Couple Unified.BridgeScale
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ}

def through (τ : Ω → ℝ≥0) : ℝ≥0 × Ω → ℝ :=
  {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ τ p.2}.indicator (fun _ => 1)

theorem through_pred {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable[F.predictable] (through τ) := by
  have hm := SheTheorem.predictable_stochasticInterval hτ
  simp only [WithTop.coe_le_coe] at hm
  exact measurable_const.indicator hm

omit m in
theorem testedClock_stop (a : Index) (H : Ω → ℝ≥0 → ℝ → ℝ) (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    testedClock a H (through τ) T ω = amplitudeClock a H 0 (min (τ ω) T) ω := by
  let g := fun s => ∫⁻ y, ‖H ω s y‖ₑ ^ a.val ∂volume
  have he : (fun s => ENNReal.ofReal (through τ (s,ω)) * g s) =
      (Ioc 0 (τ ω)).indicator g := by
    funext s
    by_cases h : 0 < s ∧ s ≤ τ ω <;> simp [through,indicator,h]
  have hs : Ioc 0 (τ ω) ∩ Ioc 0 T = Ioc 0 (min (τ ω) T) := by
    ext s
    simp only [mem_inter_iff,mem_Ioc,le_min_iff]
    tauto
  change (∫⁻ s in Ioc 0 T, ENNReal.ofReal (through τ (s,ω)) * g s ∂timeMeasure) = _
  rw [he,lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,hs]
  rfl

theorem relative_driver_pred (ha : MeasurableSet A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v) :
    MarkedPredictable F (driver (relative A ξ γ X Y u v)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := (relative_pred ha hx hy).comp
    (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
  exact h.mul (measurable_snd.snd.max measurable_const)

theorem stopped_log_square [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A)
    (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let τ := costStop a (driver R)
    (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
    (∀ ω, Monotone (fun n => τ n ω)) ∧
    (∀ᵐ ω ∂Q, ∀ᶠ n in atTop, T ≤ τ n ω) ∧
    ∀ n, (∫⁻ ω, testedJumps D Z (through (τ n)) T ω ∂Q) =
        ENNReal.ofReal (c₂ a) * ∫⁻ ω, amplitudeClock a R 0 (min (τ n ω) T) ω ∂Q ∧
      (∫⁻ ω, testedJumps D Z (through (τ n)) T ω ∂Q) < ∞ := by
  intro R Z Q τ
  have hp : MarkedPredictable F (driver R) := relative_driver_pred ha hx hy
  have ht := costStop_stop hp a
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hq : IsProbabilityMeasure Q :=
    (mass_bias hA hx hy hu (lower_root hξ hγ hx hy ho hu) ho hd he T).1
  refine ⟨ht,costStop_mono a (driver R),?_,?_⟩
  · filter_upwards [relative_under_bias hA hξ hγ hx hy hu ho hd he T] with ω hw
    have hc : spent a (driver R) ω T < ∞ := by
      have hf : amplitudeClock a R 0 T ω < ∞ := hw.1
      rw [← recover_clock a hp,ENNReal.mul_lt_top_iff] at hf
      rcases hf with h|h|h
      · exact h.2
      · exact ((ENNReal.inv_ne_zero.mpr (C_lt_top a).ne) h).elim
      · exact h.trans_lt ENNReal.zero_lt_top
    obtain ⟨k,hk⟩ := exists_nat_gt T
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hc.ne
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hj'
    exact costStop_ge (hk.le.trans (Nat.cast_le.mpr hn)) (hj.le.trans (Nat.cast_le.mpr hj'))
  · intro n
    have h := (log_square_compensation ha hA hξ hγ hx hy ho hd he (through_pred (ht n)) T).2
    simp_rw [testedClock_stop] at h
    refine ⟨h,h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
    have hb (ω) : amplitudeClock a R 0 (min (τ n ω) T) ω ≤ (C a)⁻¹ * n := by
      rw [← recover_clock a hp]
      exact mul_le_mul_right ((spent_mono _ _ _ (min_le_left ..)).trans
        (costStop_bound a (driver R) n ω)) _
    refine lt_of_le_of_lt (lintegral_mono hb) ?_
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (C_pos a).ne').lt_top
      (ENNReal.natCast_ne_top _).lt_top

end Unified.Local16
