import Actual.DeltaMoment
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

def whiteSpace (γ t q : ℝ) (μ : FiniteMeasure ℝ) :=
  ((whiteC q)^(1/q:ℝ)).toReal * (whiteDiffC γ t q μ)^(1/2:ℝ)

def jumpSpace (α : Stable.Index) (γ t q H : ℝ) (μ : FiniteMeasure ℝ) :=
  ((jumpC α q)^(1/q:ℝ)).toReal * (jumpDiffC α γ t H μ)^(1/α.val:ℝ)

theorem gaussian_spatial (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < T) (hq : 2 ≤ q) :
    let L := whiteSpace γ T q μ
    0 ≤ L ∧ ∀ x z,
      eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (L * |x-z|^(1/2:ℝ)) := by
  let C := whiteDiffC γ T q μ
  obtain ⟨hC,hA⟩ := gaussian_clock h (NNReal.coe_pos.mpr ht) hq
  let A := fun x z => (∫⁻ ω, incrementClock u 2 γ T x z ω ^ (q/2) ∂P) ^ (1/(q/2) : ℝ)
  let B := ((whiteC q)^(1/q:ℝ)).toReal
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  change 0 ≤ C at hC
  refine ⟨show 0 ≤ B * C^(1/2:ℝ) by positivity,
    clock_to_increment (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1/2) hC hb _ A ?_ ?_⟩
  · intro x z
    simpa [A] using hA x z
  intro x z
  have hg : 0 < γ := by linarith [h.admissible.1]
  have hm : Measurable (incrementClock u 2 γ T x z) := by
    rw [← delta_clock h.paths (by norm_num) hg]
    exact (delta_pred h.paths.predictable γ T x z).clock _ _ _
  have hp : 0 < q/2 := by linarith
  have hf : (∫⁻ ω, incrementClock u 2 γ T x z ω ^ (q/2) ∂P) ≠ ∞ := by
    intro he
    specialize hA x z
    rw [he,ENNReal.top_rpow_of_pos (by positivity)] at hA
    exact ENNReal.ofReal_ne_top (top_unique hA)
  unfold A
  rw [← ENNReal.rpow_mul,show (1/(q/2))*(1/2) = 1/q by ring]
  apply gaussian_moment h ht (by linarith)
  filter_upwards [ae_lt_top (hm.pow_const (q/2)) hf] with ω hw h'
  rw [h',ENNReal.top_rpow_of_pos hp] at hw
  exact lt_irrefl _ hw

theorem stable_spatial (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) (hq : 1 ≤ q)
    (hlt : q < α.val) (hH : 0 < H) (hH' : H < min 1 ((3-α.val)/α.val)) :
    let L := jumpSpace α γ T q H μ
    0 ≤ L ∧ ∀ x z,
      eLpNorm (fun ω => noisePart μ X ht x ω - noisePart μ X ht z ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (L * |x-z|^H) := by
  let C := jumpDiffC α γ T H μ
  obtain ⟨hC,hA⟩ := stable_clock h (NNReal.coe_pos.mpr ht) hH hH'
  let B := ((jumpC α q)^(1/q:ℝ)).toReal
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  have ha0 := zero_lt_one.trans α.property.1
  change 0 ≤ C at hC
  refine ⟨show 0 ≤ B * C^(1/α.val:ℝ) by positivity,clock_to_increment ha0 hH hC hb _ _ hA ?_⟩
  intro x z
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) h.admissible.1
  have hm : Measurable (incrementClock u α.val γ T x z) := by
    rw [← delta_clock h.paths ha0 hg]
    exact (delta_pred h.paths.predictable γ T x z).clock _ _ _
  have hf := ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hA x z))
  have hq0 := zero_lt_one.trans_le hq
  have he := prob_power (P:=P) (by positivity : 0 < q/α.val) ((div_le_one ha0).mpr hlt.le) hm
  apply (stable_moment h ht hq hlt (hf.mono fun _ hw => hw.ne)).trans
  apply mul_le_mul_right
  apply (ENNReal.rpow_le_rpow he (by positivity : 0 ≤ 1/q)).trans_eq
  rw [← ENNReal.rpow_mul,show q/α.val*(1/q) = 1/α.val by field_simp]

end SHEClosed.Actual.Regularity
