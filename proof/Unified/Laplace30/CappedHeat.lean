import Unified.Laplace30.OrdinaryShort

/-! No order theorem from the lattice. The one-start loss is bounded
by the heat test clipped before it is integrated against the start. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}

theorem Test.smooth_test (hf : Test f L) {t : ℝ} (ht : 0 < t) :
    Test (smooth t f) L := by
  have mh : Measurable (fun p : ℝ × ℝ => heatKernel t (0-p.2) * f (p.1+p.2)) :=
    (((continuous_heatKernel ht).measurable.comp (measurable_const.sub measurable_snd)).mul
      (hf.measurable.comp (measurable_fst.add measurable_snd)))
  refine ⟨(mh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable,?_,?_⟩
  · intro x
    exact integral_nonneg (fun y => mul_nonneg (heatKernel_pos ht (0-y)).le (hf.nonneg _))
  intro x
  have h := integrable_heatKernel_sub ht 0
  have hi : Integrable (fun y => heatKernel t (0-y) * f (x+y)) :=
    h.mul_bdd (hf.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hf.nonneg _)]; exact hf.bound _)
  refine (integral_mono hi (h.mul_const L)
    (fun y => mul_le_mul_of_nonneg_left (hf.bound _) (heatKernel_pos ht (0-y)).le)).trans_eq ?_
  rw [integral_mul_const,integral_heatKernel_sub ht,one_mul]

def cappedHeat (t b : ℝ) (f : ℝ → ℝ) (μ : State) :=
  ∫ x, min b (smooth t f x) ∂μ.toMeasure

theorem Test.cap_test (hf : Test f L) {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    Test (fun x => min b (smooth t f x)) b := by
  have hm := hf.smooth_test ht
  exact ⟨measurable_const.min hm.measurable, fun x => le_min hb (hm.nonneg x),
    fun _ => min_le_left _ _⟩

theorem Test.cap_add (hf : Test f L) {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (μ ν : State) :
    cappedHeat t b f (μ+ν) = cappedHeat t b f μ + cappedHeat t b f ν := by
  have hc := hf.cap_test ht hb
  unfold cappedHeat
  rw [FiniteMeasure.toMeasure_add,integral_add_measure (hc.int μ) (hc.int ν)]

theorem Test.cap_le (hf : Test f L) {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (μ : State) :
    cappedHeat t b f μ ≤ b * mass μ := (hf.cap_test ht hb).obs_bound μ

theorem Test.cap_split (hf : Test f L) {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (μ : State) :
    ∃ K : Set ℝ, MeasurableSet K ∧
      cappedHeat t b f μ = b * mass (μ.restrict K) +
        ∫ x, smooth t f x ∂(μ.restrict Kᶜ).toMeasure := by
  let K := {x | b ≤ smooth t f x}
  have hk : MeasurableSet K := measurableSet_le measurable_const (hf.smooth_test ht).measurable
  refine ⟨K,hk,?_⟩
  have h₁ : cappedHeat t b f (μ.restrict K) = b * mass (μ.restrict K) := by
    unfold cappedHeat
    refine (integral_congr_ae (g := fun _ => b) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ := μ.toMeasure) hk] with x hx
      exact min_eq_left hx
    · rw [integral_const,smul_eq_mul,mul_comm]
      rfl
  have h₂ : cappedHeat t b f (μ.restrict Kᶜ) =
      ∫ x, smooth t f x ∂(μ.restrict Kᶜ).toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := μ.toMeasure) hk.compl] with x hx
    exact min_eq_right (le_of_not_ge hx)
  calc
    _ = cappedHeat t b f (μ.restrict K + μ.restrict Kᶜ) := by rw [restriction_split μ hk]
    _ = _ := by rw [hf.cap_add ht hb,h₁,h₂]

theorem clipped_loss (hs : SchemeTerminal.{u} r γ T P)
    (ok : RootAux.Admissible α γ) (ht : 0 < T) (hf : Test f L) (hb : 0 ≤ b)
    {δ : ℝ} (loss : ∀ ν, 1 - value P f ν ≤ b * mass ν + δ) (μ : State) :
    1 - value P f μ ≤ cappedHeat T b f μ + δ := by
  obtain ⟨K,hk,he⟩ := hf.cap_split (NNReal.coe_pos.mpr ht) hb μ
  have h := (hs.delta_heat ok ht hf (μ.restrict K) (μ.restrict Kᶜ)).2
  unfold delta at h
  rw [restriction_split μ hk] at h
  rw [he]
  linarith [loss (μ.restrict K)]

end Unified.Laplace30
