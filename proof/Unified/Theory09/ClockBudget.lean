import Unified.Theory09.ClockRate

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

variable {L R n : ℕ}


omit m in
theorem rate_bound {ω : Ω} (hx : IsCadlag (fun s => X s ω)) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C)
    (hm : Measurable (markField γ u (test R) ω))
    {S : ℝ≥0} (hs : S ≤ massStop (fun t => X t ω) T L)
    (hc : spent a (clockField γ u R) ω S ≤ n)
    (hp : IntegrableOn (signedRate a γ X u R ω) (Ioc (0:ℝ) S)) :
    (∫ r in Ioc (0:ℝ) S, |signedRate a γ X u R ω r|) ≤ n + S * (1/2 * C * L : ℝ) := by
  let b := markField γ u (test R) ω
  let K := 1/2 * C * (L:ℝ)
  have hn (p) : 0 ≤ b p := mark_pos γ u (test_nonneg R) (ω,p)
  obtain ⟨hi,he⟩ := plain_rate (a := a) hm hn S (hc.trans_lt (ENNReal.natCast_lt_top _))
  have hr : (∫ r in Ioc (0:ℝ) S, markRate a b r) ≤ n := by
    refine he.le.trans ?_
    have h := lintegral_mono (μ := (intensity a).restrict (before S))
      (fun p => psi_cost (hn p))
    have hj := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (h.trans hc)
    rw [ENNReal.toReal_natCast] at hj
    simp only [← ofReal_norm] at hj
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_lintegral_norm _).trans hj
  have hk : IntegrableOn (fun _ : ℝ => K) (Ioc (0:ℝ) S) := integrableOn_const measure_Ioc_lt_top.ne
  have hle : (∫ r in Ioc (0:ℝ) S, |signedRate a γ X u R ω r|) ≤
      ∫ r in Ioc (0:ℝ) S, markRate a b r + K := by
    refine integral_mono_ae hp.abs (hi.integrable.add hk.integrable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
      (left_ae_pair hx (second_test (show Gaussian.IsTest (test R) from test_smooth R)))]
      with r h h'
    have hmass := left_mass_le hx (Real.toNNReal_pos.mpr h.1)
      ((Real.toNNReal_le_iff_le_coe.mpr h.2).trans hs)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_of_nonneg (show 0 ≤ markRate a b r from
        integral_nonneg (fun _ => psi_nonneg _))).le
    · unfold halfDrift Gaussian.drift
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),h' h.1,← Real.norm_eq_abs]
      unfold K
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((pairing_bound hd _).trans
        (mul_le_mul_of_nonneg_left hmass hC)) (by norm_num)
  rw [integral_add hi hk,setIntegral_const,Measure.real,Real.volume_Ioc,
    ENNReal.toReal_ofReal (by simp),smul_eq_mul,sub_zero] at hle
  exact hle.trans (add_le_add_left hr _)

def shortRate (S : ℝ≥0) (p : ℝ → ℝ) := (Iic (S:ℝ)).indicator p

theorem short_integral (S : ℝ≥0) (p : ℝ → ℝ) (r : ℝ) :
    clockPrimitive (shortRate S p) r = clockPrimitive p (min S r.toNNReal : ℝ≥0) := by
  rw [clockPrimitive,shortRate,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,clockPrimitive]
  congr 2
  ext x
  simp only [mem_inter_iff,mem_Iic,mem_Ioc,NNReal.coe_min,Real.coe_toNNReal',le_min_iff,le_max_iff]
  grind

theorem short_bound (S : ℝ≥0) (p : ℝ → ℝ) (hi : IntegrableOn p (Ioc (0:ℝ) S)) (r : ℝ) :
    IntegrableOn (shortRate S p) (Ioc 0 r) ∧
    (∫ x in Ioc 0 r, |shortRate S p x|) ≤ ∫ x in Ioc (0:ℝ) S, |p x| := by
  constructor
  · rw [shortRate,integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet]
    exact hi.mono_set (by intro x hx; simp only [mem_inter_iff,mem_Ioc,mem_Iic] at *; tauto)
  · have he : (fun x => |shortRate S p x|) = shortRate S (fun x => |p x|) := by
      funext x
      by_cases h : x ∈ Iic (S:ℝ) <;> simp [shortRate,h]
    rw [he]
    exact (short_integral _ _ _).le.trans (setIntegral_mono_set hi.abs
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ hx =>
        Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (min_le_left ..)) hx))

end Unified.Theory09
