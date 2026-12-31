import Unified.Local16.TailTest
import Unified.Local16.LogMartingale

/-! Transfer the lower-tail comparison to the original filtration under
the finite-horizon bias. Positivity is needed only under that law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {s t T : ℝ≥0} {B : Set Ω}
  {M : ℝ≥0 → Ω → ℝ} {d q : ℝ} {a : Index} {R : Ω → ℝ≥0 → ℝ → ℝ}

theorem tail_transfer (hq : 0 < q) (hq' : q < 1) (hr : (1-q) * (c₁ a/2) < fracRate a q)
    (hd : 0 < d) (hm : Adapted F M) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω)
    (hz : Martingale (fun t ω => M t ω / d) F P)
    (hp : MarkedPredictable F (driver R))
    (hdis : Dissipates F P (powerMass M q) (fracCost a q R))
    (hst : s ≤ t) (ht : t ≤ T) (hb : MeasurableSet[F s] B) (z : ℝ)
    (hgood : ∀ᵐ ω ∂Bias.law P (fun r ω => M r ω / d) T,
      0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞) :
    let Z := fun r ω => M r ω / d
    let Q := Bias.law P Z T
    let L := driftCorrected a Z R
    let K := fun r ω => (amplitudeClock a R 0 r ω).toReal
    Q (B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)}) ≤
      ENNReal.ofReal (exp (-(1-q)*z)) * Q B := by
  intro Z Q L K
  let E := {ω | 0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞ ∧
    z < log (M s ω/d) - log (M t ω/d) + (c₁ a/2)*(K t ω - K s ω)}
  have hk := clock_adapted hp a
  have hs : Measurable[F t] (M s) := (hm s).mono (F.mono hst) le_rfl
  have h₁ : Measurable[F t] (K s) := ((hk s).mono (F.mono hst) le_rfl).ennreal_toReal
  have h₂ : Measurable[F t] (K t) := (hk t).ennreal_toReal
  have he : MeasurableSet[F t] E :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) hs).inter ((measurableSet_lt (measurable_const (a := (0:ℝ))) (hm t)).inter
      ((measurableSet_lt (hk t) (measurable_const (a := (∞:ℝ≥0∞)))).inter (measurableSet_lt (measurable_const (a := z))
        (((hs.div_const d).log.sub ((hm t).div_const d).log).add
          ((measurable_const (a := c₁ a/2)).mul (h₂.sub h₁))))))
  have heq : B ∩ {ω | z < -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω)} =ᵐ[Q] E ∩ B := by
    filter_upwards [hgood] with ω h
    have he' : -(L t ω - L s ω) - (c₁ a/2)*(K t ω - K s ω) =
        log (M s ω/d) - log (M t ω/d) + (c₁ a/2)*(K t ω - K s ω) := by
      unfold L driftCorrected Z K
      ring
    simp only [mem_inter_iff,E,mem_ofPred_eq,h.1,h.2.1,h.2.2,he',true_and,and_comm]
  have hf : Measurable[F.predictable] (fracCost a q R) :=
    measurable_const.mul (rate_predictable a hp)
  have h := tail_test hq hq' hr hd hm hn hf hdis hst hb (F.le _ _ he)
    (z := z) (fun _ h => h)
  rw [measure_congr heq]
  unfold Q Z
  rw [bias_mass_event hd hz hn ht (he.inter (F.mono hst _ hb)),
    bias_mass_event hd hz hn (hst.trans ht) hb,← mul_div_assoc]
  exact ENNReal.div_le_div_right h _

end Unified.Local16
