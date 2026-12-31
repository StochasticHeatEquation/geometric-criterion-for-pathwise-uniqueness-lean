import Unified.Theory12.TerminalPositiveTestHeat
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

abbrev One := Lp ℝ 1 (volume : Measure ℝ)
def box (n : ℕ) := Icc (-(n:ℝ)) n
def mass128 (g : ℝ → ℝ) := ∫ y, heatKernel 128 y * g y
def heat (s : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  if s = 0 then g x else ∫ y, heatKernel s (x-y) * g y

def packed (A : Set (ℝ → ℝ)) : Set One :=
  {a | ∃ g ∈ A, a =ᵐ[volume] g}
def localCompact (A : Set (ℝ → ℝ)) :=
  ∀ n, TotallyBounded (packed ((fun g => (box n).indicator g) '' A))

theorem one_dist (a b : One) : dist a b = ∫ x, |a x-b x| := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with x hx
  rw [hx,Pi.sub_apply,Real.norm_eq_abs]

theorem slice (hg : Integrable g) (hs : 0 < s) (x : ℝ) :
    Integrable (fun y => heatKernel s (x-y)*g y) :=
  hg.bdd_mul ((continuous_heatKernel hs).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (heatKernel_nonneg s (x-y))).trans_le
        (heatKernel_le_at_zero hs _))

def dens (hg : Integrable g) : FiniteMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (g x)),by
    apply isFiniteMeasure_withDensity
    exact hg.lintegral_lt_top.ne⟩

theorem evolve (hg : Integrable g) (hp : 0 ≤ᵐ[volume] g) (hs : 0 < s) :
    heat s g = HeatStart.evolve (dens hg) s := by
  funext x
  rw [heat,ite_eq_right hs.ne',HeatStart.evolve,
    show (dens hg : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  rw [ENNReal.toReal_ofReal hy,smul_eq_mul,mul_comm]

theorem evolve_int (hg : Integrable g) (hp : 0 ≤ᵐ[volume] g) (hs : 0 < s) :
    Integrable (heat s g) ∧ (∫ x, heat s g x) = ∫ x, g x := by
  rw [evolve hg hp hs]
  refine ⟨HeatStart.integrable _ hs,?_⟩
  rw [HeatStart.mass _ hs,Measure.real,dens]
  change (volume.withDensity (fun x => ENNReal.ofReal (g x)) univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae hp hg.aestronglyMeasurable]

theorem heat_abs (hs : 0 < s) (g : ℝ → ℝ) (x : ℝ) :
    |heat s g x| ≤ heat s (fun y => |g y|) x := by
  simp only [heat,ite_eq_right hs.ne']
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)] using
    norm_integral_le_integral_norm (μ:=volume) (fun y => heatKernel s (x-y)*g y)

theorem heat_int (hg : Integrable g) (hs : 0 ≤ s) : Integrable (heat s g) := by
  rcases hs.eq_or_lt with e|h
  · rw [← e]; unfold heat; simpa using hg
  have p := evolve_int hg.abs (ae_of_all _ fun _ => abs_nonneg _) h
  have hm : AEStronglyMeasurable (heat s g) volume := by
    have j : AEStronglyMeasurable (fun z : ℝ × ℝ => heatKernel s (z.1-z.2)*g z.2)
        (volume.prod volume) :=
      ((continuous_heatKernel h).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    unfold heat
    simp only [ite_eq_right h.ne']
    exact j.integral_prod_right'
  exact p.1.mono' hm (ae_of_all _ fun x => heat_abs h g x)

theorem heat_sub (hg : Integrable g) (hu : Integrable u) (hs : 0 ≤ s) (x : ℝ) :
    heat s g x - heat s u x = heat s (g-u) x := by
  rcases hs.eq_or_lt with e|h
  · simp [← e,heat]
  simp only [heat,ite_eq_right h.ne',Pi.sub_apply,mul_sub]
  exact (integral_sub (slice hg h x) (slice hu h x)).symm

theorem contract (hg : Integrable g) (hs : 0 ≤ s) :
    (∫ x, |heat s g x|) ≤ ∫ x, |g x| := by
  rcases hs.eq_or_lt with e|h
  · simp [← e,heat]
  have p := evolve_int hg.abs (ae_of_all _ fun _ => abs_nonneg _) h
  exact (integral_mono (heat_int hg h.le).abs p.1 (heat_abs h g)).trans_eq p.2

theorem mass_int (hg : Integrable g) : Integrable (fun y => heatKernel 128 y * g y) :=
  hg.bdd_mul (continuous_heatKernel (by norm_num : (0:ℝ) < 128)).aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_of_nonneg (heatKernel_nonneg 128 y)).trans_le
      (heatKernel_le_at_zero (by norm_num) _))

end HAP
end Unified.Theory12
