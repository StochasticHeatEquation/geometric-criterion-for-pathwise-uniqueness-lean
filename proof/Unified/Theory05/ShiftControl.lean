import Unified.Theory05.ShiftWeak

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]


theorem event_bound {D : Ω → ℝ} (hd : Integrable D P) (hn : ∀ ω, 0 ≤ D ω)
    (h₂ : Integrable (fun ω => D ω ^ 2) P) {b : ℝ} (hb : (∫ ω, D ω ^ 2 ∂P) ≤ b)
    (E : Set Ω) : (law P D).real E ^ 2 ≤ b * P.real E := by
  have hpos : 0 ≤ᵐ[P.restrict E] D := ae_of_all _ hn
  have he : (law P D).real E = ∫ ω in E, D ω ∂P := by
    rw [Measure.real,law,withDensity_apply',← ofReal_integral_eq_lintegral_ofReal
      hd.integrableOn hpos,ENNReal.toReal_ofReal (integral_nonneg hn)]
  have hx : MemLp D 2 (P.restrict E) :=
    (memLp_two_iff_integrable_sq hd.integrableOn.aestronglyMeasurable).mpr h₂.integrableOn
  have hy : MemLp (fun _ : Ω => (1:ℝ)) 2 (P.restrict E) := memLp_const _
  have hxy : inner ℝ (hx.toLp _) (hy.toLp _) = ∫ ω in E, D ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with ω h k
    change inner ℝ (hx.toLp _ ω) (hy.toLp _ ω) = D ω
    rw [h,k]
    simp
  have hc := real_inner_mul_inner_self_le (hx.toLp _) (hy.toLp _)
  rw [hxy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,Noise.toLp_sq,Noise.toLp_sq] at hc
  have hh : (∫ ω in E, D ω ^ 2 ∂P) ≤ b :=
    (setIntegral_le_integral h₂ (ae_of_all _ fun _ => sq_nonneg _)).trans hb
  rw [he,sq]
  simp only [one_pow,setIntegral_one_eq_measureReal] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right hh measureReal_nonneg)

end Shift

open Unified
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  (W : WhiteNoise P F)

/-- The tilted equation holds for the same solution, on the original
filtration. The noise and law are chosen before the weak test. -/
theorem short_weak (sc : Scalar W) (reg : ContinuousEnergy F P)
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (sol : Gaussian.Solution W γ μ X u)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable sol.paths.predictable γ N δ
    let lk := kernel_local P ha hs u sol.admissible.2.le N δ
    let Z := likelihood W pk lk
    let Q := law P (Z δ)
    Martingale (cap Z δ) F P ∧
    (∀ E : Set Ω, Q.real E ^ 2 ≤ Real.exp (budget A γ N δ) * P.real E) ∧
    ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧
      ∃ _hc : F.IsComplete Q, Paths.PathData Q F 2 μ X u ∧
      ∃ V : WhiteNoise Q F, V.value = Noise.value W K ∧
        ∀ f (hf : Gaussian.IsTest f), Shift.Tilted V γ μ X u sol.paths.predictable A N δ f hf := by
  intro K pk lk Z Q
  obtain ⟨hm,hb,_⟩ := short_control_law W sc reg ha hs sol.paths.predictable sol.admissible.2.le N δ
  obtain ⟨hq,hQ,hP,hc,V,hv,_⟩ := Noise.short_white W sc reg ha hs sol.paths.predictable
    sol.admissible.2.le N δ
  refine ⟨hm,?_,hq,hQ,hP,hc,Shift.paths hQ sol.paths,V,hv,Shift.weak W V reg hQ hv ha hs sol⟩
  have hi : Integrable (Z δ) P := by simpa only [cap,min_self] using hm.integrable δ
  have hh := hb δ
  simp only [cap,min_self] at hh
  exact Shift.event_bound hi (fun ω => (positive W pk lk δ ω).le) hh.1 hh.2

#print axioms short_weak
end Theory05.Walsh
