import Unified.DotTakeover.Halfline.HalflineFinal
import Unified.DotTakeover.Halfline.HalflineKilledMeanAll
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice
variable {H : Set ℝ} {d : ℝ}
def Pfree (t : ℝ) (g : ℝ → ℝ) (y : ℝ) := ∫ x, heatKernel t (x-y)*g x
def Pkilled (H : Set ℝ) (d t : ℝ) (g : ℝ → ℝ) (y : ℝ) := ∫ x, killed H d t x y*g x
variable {g : ℝ → ℝ} {B : ℝ}
theorem free_spread_literal (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B)
    (σ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, g x ∂spread σ ht) = ∫ y, Pfree t g y ∂σ := by
  have hm : Measurable (fun x => (HeatStart.evolve σ t x).toNNReal) :=
    measurable_real_toNNReal.comp (heat_profile_meas σ |>.comp (measurable_const.prodMk measurable_id))
  change (∫ x, g x ∂Paths.densityMeasure (fun x => (HeatStart.evolve σ t x).toNNReal)) = _
  rw [Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (HeatStart.nonneg σ _ _),smul_eq_mul]
  let I := rawInitial σ
  have hI := (emission_int I t).mul_bdd (mg.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => by change ‖g z.1‖ ≤ B; rw [Real.norm_of_nonneg (pg _)]; exact bg _)
  simp_rw [← rawInitial_heat σ t]
  unfold Limit.density
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f:=fun x z => emission I t x z * g x) hI]
  apply integral_congr_ae
  filter_upwards with y
  unfold Pfree
  apply integral_congr_ae
  filter_upwards with x
  simp only [emission,I,rawInitial,id_eq,NNReal.coe_zero,sub_zero,mul_one]
  rw [← neg_sub x y,heatKernel_neg]

theorem killed_spread_literal (side : H = Ioi d ∨ H = Iio d)
    (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B)
    (β : FiniteMeasure ℝ) (t : ℝ) :
    (∫ x, g x ∂killedSpread H d β t) = ∫ y, Pkilled H d t (H.indicator g) y ∂β := by
  have hm : Measurable (fun x => seedK H d β (t,x)) :=
    (seed_slices side β t 0).meas.comp (measurable_const.prodMk measurable_id)
  have hnn : Measurable (fun x => (seedK H d β (t,x)).toNNReal) := measurable_real_toNNReal.comp hm
  rw [killedSpread_coe side,Paths.densityMeasure,integral_withDensity_eq_integral_smul hnn]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (seed_nonneg side β _ _),smul_eq_mul]
  let I := rawInitial β
  have hI := (emit_killed_int side I t).mul_bdd (mg.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun z => by change ‖g z.1‖ ≤ B; rw [Real.norm_of_nonneg (pg _)]; exact bg _)
  simp_rw [← killed_raw_initial β t]
  unfold densityKilled
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f:=fun x z => emitKilled (H:=H) (d:=d) I t x z * g x) hI]
  apply integral_congr_ae
  filter_upwards with y
  unfold Pkilled
  apply integral_congr_ae
  filter_upwards with x
  simp only [emitKilled,I,rawInitial,id_eq,NNReal.coe_zero,sub_zero,mul_one]
  by_cases hx : x ∈ H
  · simp [hx]
  · simp [killed,hx]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F F' : Filtration ℝ≥0 m} [F.IsComplete P] [F'.IsComplete P]
    {α : Index} {k : ℕ} (D : MarkedPRM α P F) (E : MarkedPRM α P F') (L : Layer α k)
    (σ : FiniteMeasure ℝ) {a γ : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "b" => SHEClosed.Conditional.Scheme.power (α:=a)
local notation "β" => restrictStart σ H
local notation "U" => rawPath D L σ b hk hg
local notation "V" => rawPath E L σ b hk hg
local notation "Y" => killedMeasure (H:=H) (d:=d) D L β hk hg

theorem halfline_mark_loss_literal (side : H = Ioi d ∨ H = Iio d)
    (h : Admissible a γ) (hc : ∀ᵐ ω ∂P, (D.N ω).restrict (spatialSide H) = (E.N ω).restrict (spatialSide H))
    {t : ℝ≥0} (ht : 0 < t) (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ω, ∫ x, g x ∂((U t ω : Measure ℝ).toSignedMeasure - (V t ω : Measure ℝ).toSignedMeasure).totalVariation ∂P) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂β) := by
  have hb := restrictStart_support σ (open_side side).measurableSet
  have hl := restrictStart_le σ H
  rw [← free_spread_literal mg pg bg σ (NNReal.coe_pos.mpr ht),
    ← killed_spread_literal side mg pg bg β t]
  exact halfline_loss_reduce mg pg bg
    ((raw_adapted D L σ b hk hg h t).mono (F.le _) le_rfl)
    ((raw_adapted E L σ b hk hg h t).mono (F'.le _) le_rfl)
    ((killed_measure_adapted_all D L β hk hg side hb hl h ht).mono (F.le _) le_rfl)
    (paired_lower_order D E L σ hk hg side hc ht)
    (raw_mean_measure D L σ b hk hg h ht) (raw_mean_measure E L σ b hk hg h ht)
    (killed_mean_measure_all D L β hk hg side hb hl h ht)

#print axioms free_spread_literal
#print axioms killed_spread_literal
#print axioms halfline_mark_loss_literal
end SHEClosed.Actual.Takeover.Halfline
