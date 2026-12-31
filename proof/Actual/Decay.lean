import Actual.Variation
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual

def fade (k γ C t : ℝ) := C * (t^k + t^(k*(1-γ)))

theorem cutoff_bound {d c m v w C γ : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hw : 0 ≤ w) (hC : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1)
    (h : d ≤ C * (v + w*m^γ)) (ht : d ≤ 2*m) :
    d ≤ C * (v+w) * (c + m) + 2 * (m - m*c) := by
  have hp : m^γ ≤ 1+m := by
    rcases le_total m 1 with hl|hl
    · exact (Real.rpow_le_one hm hl hg).trans (le_add_of_nonneg_right hm)
    · exact (Real.rpow_le_rpow_of_exponent_le hl hg'.le).trans (by simp)
  have hb : d*c ≤ C * (v+w) * (c+m) := by
    refine (mul_le_mul_of_nonneg_right h hc).trans ?_
    rw [mul_assoc,mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC
    have hl : m^γ*c ≤ c + m := by
      refine (mul_le_mul_of_nonneg_right hp hc).trans ?_
      nlinarith
    rw [add_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hv)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hw)
  nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hc')]

def upper (μ : FiniteMeasure ℝ) (k γ C : ℝ) (n : ℕ) (t : ℝ) :=
  fade k γ C t * ((∫ x, cutoff n x) + μ.toMeasure.real univ) +
    2 * (μ.toMeasure.real univ - ∫ x, HeatStart.evolve μ t x * cutoff n x)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

theorem variation_upper (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ x, TerminalResult P X μ ht x k γ qs C) (hq : 1 ∈ qs)
    (hg : 0 ≤ γ) (hg' : γ < 1) (hC : 0 ≤ C 1)
    (hd : ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω)) (n : ℕ) :
    (∫⁻ ω, variation μ (X T ω) T ∂P) ≤ ENNReal.ofReal (upper μ k γ (C 1) n T) := by
  let M := HeatStart.evolve μ T
  let d := fade k γ (C 1) T
  let b (x : ℝ) := d * (cutoff n x + M x) + 2 * (M x - M x * cutoff n x)
  have hm : Integrable M := HeatStart.integrable μ ht
  have hm' (x) : 0 ≤ M x := HeatStart.nonneg μ T x
  have hc : Integrable (cutoff n) := (cutoff n).integrable
  have hp : Integrable (fun x => M x * cutoff n x) := hm.mul_bdd
    (cutoff n).continuous.aestronglyMeasurable (ae_of_all _ fun x => (cutoff_spec.2.1 n x).2)
  have hi₁ : Integrable (fun x => cutoff n x + M x) := hc.add hm
  have hi₂ : Integrable (fun x => M x - M x * cutoff n x) := hm.sub hp
  have hi : Integrable b := (hi₁.const_mul d).add (hi₂.const_mul 2)
  have he : (∫ x, b x) = upper μ k γ (C 1) n T := by
    unfold b
    rw [integral_add (hi₁.const_mul d) (hi₂.const_mul 2),integral_const_mul,integral_const_mul,
      integral_add hc hm,integral_sub hm hp]
    have hh : (∫ x, M x) = μ.toMeasure.real univ := HeatStart.mass μ ht
    rw [hh]
    rfl
  have hx (x : ℝ) : 0 ≤ b x ∧ error P X μ ht x ≤ ENNReal.ofReal (b x) := by
    obtain ⟨h₁,h₂⟩ := error_bounds ht (h x) hq
    have hc' := (cutoff_spec.2.1 n x).1
    have hc'' := (le_abs_self _).trans (show |cutoff n x| ≤ 1 from (cutoff_spec.2.1 n x).2)
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
    have hh : (error P X μ ht x).toReal ≤ b x := by
      apply cutoff_bound hc' hc'' (hm' x) (by positivity) (by positivity) hC hg hg'
      · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans
          (ENNReal.toReal_ofReal (by have := hm' x; positivity)).le
      · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂).trans
          (ENNReal.toReal_ofReal (by have := hm' x; positivity)).le
    exact ⟨ENNReal.toReal_nonneg.trans hh,by
      simpa only [ENNReal.ofReal_toReal hf] using ENNReal.ofReal_le_ofReal hh⟩
  rw [variation_mean ha ht h hd,← he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hx x).1)]
  exact lintegral_mono fun x => (hx x).2

end SHEClosed.Actual
