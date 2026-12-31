import Unified.Local16.VectorRisk
import Unified.Local16.RootMoment

/-! The actual Hilbert integrand z⁺ • H for stable marks. Only almost
sure finiteness of the time-space α-clock is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω → ℝ≥0 → ℝ → E}
open Unified.BridgeScale

def marked (H : Ω → ℝ≥0 → ℝ → E) (z : Ω × Point) :=
  max z.2.2.2 0 • H z.1 z.2.1 z.2.2.1

def sizeField (H : Ω → ℝ≥0 → ℝ → E) (ω : Ω) (t : ℝ≥0) (y : ℝ) := ‖H ω t y‖

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem marked_norm (H : Ω → ℝ≥0 → ℝ → E) :
    (fun z => ‖marked H z‖) = driver (sizeField H) := by
  funext z
  rw [marked,norm_smul,Real.norm_of_nonneg (le_max_right ..),mul_comm]
  rfl

omit [CompleteSpace E] in
theorem marked_pred
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) :
    Vector.Pred F (marked H) ∧ MarkedPredictable F (driver (sizeField H)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
  have hu' := h.comp (measurable_fst.prodMk hx)
  have hp : Vector.Pred F (marked H) :=
    ((measurable_snd.comp measurable_snd).max measurable_const).smul hu'
  rw [← marked_norm]
  exact ⟨hp,Measurable.norm hp⟩

theorem vector_stable
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2))
    (hi : ∀ t, ∀ᵐ ω ∂P, amplitudeClock a (sizeField H) 0 t ω < ∞) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let X := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z)
      (Vector.thin a (marked H) n)
    ∃ J : ℝ≥0 → Ω → E, (∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂Q, TendstoUniformlyOn (fun n t => X (φ n) t ω) (fun t => J t ω) atTop (Iic T)) ∧
      ∀ r : ℝ, 0 < r →
        Tendsto (fun n => Q {ω | ∃ t ≤ T, r < ‖X n t ω - J t ω‖}) atTop (𝓝 0) ∧
        Q {ω | ∃ t ≤ T, r < ‖J t ω‖} ≤ 15 * max 1 (C a) *
          ∫⁻ ω, min 1 (amplitudeClock a (sizeField H) 0 T ω / ENNReal.ofReal (r^a.val)) ∂Q := by
  intro Q X
  obtain ⟨hp,hg⟩ := marked_pred h
  have hc : LocalCost a P (fun z => ‖marked H z‖) := by
    rw [marked_norm]
    intro t
    filter_upwards [hi t] with ω hw
    have he := scaled_driver a hg t ω (by norm_num : (0:ℝ) < 1)
    simp only [div_one,Real.one_rpow,ENNReal.ofReal_one] at he
    rw [he]
    exact ENNReal.mul_lt_top (C_lt_top a) hw
  obtain ⟨J,hJ,ht⟩ := c.vector_risk D hl hu hb hp hc T
  refine ⟨J,hJ,fun r hr => ⟨(ht r hr).1,(ht r hr).2.trans ?_⟩⟩
  rw [mul_assoc,← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top (C_lt_top a)).ne]
  refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min ((min_le_left ..).trans (le_max_left ..)) ?_
  refine (min_le_right ..).trans (le_trans ?_ (mul_le_mul_left (le_max_right ..) _))
  rw [← scaled_driver a hg T ω hr,← marked_norm]

end Unified.Local16.Control
