import Unified.Theory09.FactorMartingale

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

def markRate (a : Index) (b : Point → ℝ) (s : ℝ) :=
  ∫ q : ℝ × ℝ, psi (b (s.toNNReal,q)) ∂(volume.prod (marks a))

theorem rate_integral (a : Index) (b : Point → ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0)
    (hi : IntegrableOn (fun p : Point => w p.1 * psi (b p)) (before t) (intensity a)) :
    IntegrableOn (fun s : ℝ => w s.toNNReal * markRate a b s) (Ioc (0:ℝ) t) ∧
      (∫ s in Ioc (0:ℝ) t, w s.toNNReal * markRate a b s) =
        ∫ p in before t, w p.1 * psi (b p) ∂intensity a := by
  have ht : before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [before,hpos]
  unfold IntegrableOn at *
  rw [Measure.restrict_congr_set ht,intensity,← Measure.restrict_prod_eq_prod_univ] at hi ⊢
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext; simp
  have hm : Measure.map NNReal.toReal
      (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)) =
      volume.restrict (Ioc (0:ℝ) (t:ℝ)) := by
    rw [← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  rw [← hm,he.integrable_map_iff,he.integral_map,integral_prod _ hi]
  have h := hi.integral_prod_left
  simp only [Function.comp_def,markRate,Real.toNNReal_coe,integral_const_mul] at h ⊢
  exact ⟨h,trivial⟩

theorem plain_rate {b : Point → ℝ} (hp : Measurable b) (hn : ∀ p, 0 ≤ b p)
    (t : ℝ≥0) (hc : (∫⁻ p in before t, Stable.cost (b p) ∂intensity a) < ∞) :
    IntegrableOn (markRate a b) (Ioc (0:ℝ) t) ∧
    clockPrimitive (markRate a b) t = ∫ p in before t, psi (b p) ∂intensity a := by
  have hi : IntegrableOn (fun p => psi (b p)) (before t) (intensity a) := by
    have hm : Measurable psi := by unfold psi; fun_prop
    exact ⟨(hm.comp hp).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ((lintegral_mono fun p => psi_cost (hn p)).trans_lt hc)⟩
  simpa only [one_mul,clockPrimitive] using rate_integral a b (fun _ => 1) t (by simpa using hi)

end Unified.Theory09
