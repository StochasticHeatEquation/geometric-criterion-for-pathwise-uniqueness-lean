import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Group07

variable {Ω S H : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω} {ν : Measure S}

/-- Postcomposition of one elementary cell, including the pair of
    random variables which is independent of the count. -/
theorem projected_cell [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [SFinite ν] (A : H →L[ℝ] H)
    {G J : Lp H 2 (P.prod ν)} {U Z B : Lp H 2 P} {s : Set S}
    {N : Ω → ℕ} {ξ : Ω → ℝ}
    (free : ∀ᵐ p ∂P.prod ν, p.2 ∈ s → G p = 0)
    (input : ∀ᵐ p ∂P.prod ν, J p = s.indicator (fun _ => B p.1) p.2 + G p)
    (ind : IndepFun (fun ω => (U ω,B ω)) N P)
    (output : ∀ᵐ ω ∂P, Z ω = ξ ω • B ω) :
    (∀ᵐ p ∂P.prod ν, p.2 ∈ s → A.compLp G p = 0) ∧
    (∀ᵐ p ∂P.prod ν, A.compLp J p =
      s.indicator (fun _ => A.compLp B p.1) p.2 + A.compLp G p) ∧
    IndepFun (fun ω => (A.compLp U ω,A.compLp B ω)) N P ∧
    (∀ᵐ ω ∂P, A.compLp Z ω = ξ ω • A.compLp B ω) := by
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [free,A.coeFn_compLp G] with p hp he h
    rw [he,hp h,map_zero]
  · have eb : ∀ᵐ p ∂P.prod ν, A.compLp B p.1 = A (B p.1) :=
      Measure.quasiMeasurePreserving_fst.ae (A.coeFn_compLp B)
    filter_upwards [input,A.coeFn_compLp J,A.coeFn_compLp G,eb] with p hp hj hg hb
    by_cases hs : p.2 ∈ s <;> simp [hj,hp,hg,hb,hs]
  · have f : Measurable (fun x : H × H => (A x.1,A x.2)) :=
      (A.continuous.measurable.comp measurable_fst).prodMk (A.continuous.measurable.comp measurable_snd)
    refine (ind.comp f measurable_id).congr ?_ EventuallyEq.rfl
    filter_upwards [A.coeFn_compLp U,A.coeFn_compLp B] with ω hu hb
    simp [hu,hb]
  · filter_upwards [output,A.coeFn_compLp Z,A.coeFn_compLp B] with ω ho hz hb
    rw [hz,hb,ho,map_smul]

theorem projected_l2 (A : H →L[ℝ] H) (U : Lp H 2 P) :
    ‖A.compLp U‖ₑ^2 = ∫⁻ ω, ‖A (U ω)‖ₑ^2 ∂P := by
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.stronglyMeasurable _).aestronglyMeasurable,ENNReal.toReal_ofNat,← ENNReal.rpow_mul_natCast]
  norm_num
  apply lintegral_congr_ae
  filter_upwards [A.coeFn_compLp U] with ω he
  rw [he]

/-- A deterministic projection passes through the closure with L2
    convergence on the input side and only probability convergence on the output side. -/
theorem projected_closure (A : H →L[ℝ] H)
    {G : Lp H 2 (P.prod ν)} {J : ℕ → Lp H 2 (P.prod ν)} {Z : ℕ → Lp H 2 P} {Y : Ω → H}
    (iso : ∀ j, ‖A.compLp (Z j)‖^2 = 2 * ‖A.compLp (J j)‖^2)
    (hin : Tendsto J atTop (𝓝 G))
    (hout : TendstoInMeasure P (fun j ω => Z j ω) atTop Y) :
    (∫⁻ ω, ‖A (Y ω)‖ₑ^2 ∂P) ≤ 2 * ‖A.compLp G‖ₑ^2 := by
  obtain ⟨i,hi,hy⟩ := hout.exists_seq_tendsto_ae
  let f := fun j ω => ‖A (Z (i j) ω)‖ₑ^2
  have mf (j) : Measurable (f j) :=
    (A.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable (Z (i j)))).enorm.pow_const (2:ℕ)
  have h1 : Tendsto (fun j => ‖A.compLp (J j)‖^2) atTop (𝓝 (‖A.compLp G‖^2)) :=
    (((A.compLpL 2 (P.prod ν)).continuous.tendsto G).comp hin).norm.pow 2
  have h2 : Tendsto (fun j => ‖A.compLp (Z j)‖^2) atTop (𝓝 (2 * ‖A.compLp G‖^2)) :=
    (h1.const_mul 2).congr (fun j => (iso j).symm)
  have hm : Tendsto (fun j => ∫⁻ ω, f j ω ∂P) atTop (𝓝 (2 * ‖A.compLp G‖ₑ^2)) := by
    have h := ENNReal.tendsto_ofReal (h2.comp hi.tendsto_atTop)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm] at h
    norm_num only [ENNReal.ofReal_ofNat] at h
    refine h.congr fun j => ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,projected_l2]
  rw [← hm.liminf_eq]
  refine le_trans ?_ (lintegral_liminf_le mf)
  apply lintegral_mono_ae
  filter_upwards [hy] with ω hw
  have ha := ENNReal.tendsto_ofReal (((A.continuous.tendsto _).comp hw).norm.pow 2)
  simp only [Function.comp_apply,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at ha
  exact ha.liminf_eq.ge

end Unified.Group07

#check Unified.Group07.projected_cell
#print axioms Unified.Group07.projected_cell
#check Unified.Group07.projected_l2
#print axioms Unified.Group07.projected_l2
#check Unified.Group07.projected_closure
#print axioms Unified.Group07.projected_closure
