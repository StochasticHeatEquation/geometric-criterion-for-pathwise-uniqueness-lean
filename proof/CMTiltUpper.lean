import CMSectionLift

/-! The entire edited moment follows from the ordinary q cost, for
the original initial sigma-field. No bound on a shifted path occurs
on the left side of this theorem. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    {A : Type*} [MeasurableSpace A] {g : Ω → A}

open SHEUnified.Group11.Source (Z)
variable {q γ : ℝ} {u : (A × NoiseRecord) × Z → ℝ}

theorem tilted_upper (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hs : ∀ z ∈ B.carrier, (0:ℝ) < z.1) (hg : Measurable[F 0] g)
    (mu : Measurable u) (hu : ∀ p, 0 ≤ u p) (hγ : 0 < γ) (hγ' : γ < 1)
    (hi : ∀ᵐ ω ∂P, Integrable (fun z => usual W g u (ω,z)^q) boxLaw)
    (iq : Integrable (powerMean (usual W g u) q) P) :
    let V := plusField W g B u
    (∀ᵐ ω ∂P, Integrable (fun z => V (ω,z)^(γ*q)) boxLaw) ∧
    Integrable (powerMean V (γ*q)) P ∧
    ∀ᵐ ω ∂P, P[powerMean V (γ*q) | F 0] ω ≤
      gaussianPrice ((1-γ)⁻¹) + P[powerMean (usual W g u) q | F 0] ω := by
  intro V
  let f := powerMean u (γ*q)
  let U := usual W g u
  let t := (1-γ)⁻¹
  let i := cellPrice W B t
  let j := powerMean U q
  let y := weighted W g B f
  have mg := hg.mono (F.le 0) le_rfl
  have mv : Measurable V := mu.comp
    (((mg.comp measurable_fst).prodMk (((measurable_translate _).comp
      (total_meas W)).comp measurable_fst)).prodMk measurable_snd)
  have hv : ∀ p, 0 ≤ V p := fun _ => hu _
  have mb : Measurable f := ((mu.pow_const (γ*q)).stronglyMeasurable.integral_prod_right'
    (ν:=boxLaw)).measurable
  have hb : ∀ a, 0 ≤ f a := fun a =>
    integral_nonneg (fun z => Real.rpow_nonneg (hu _) _)
  have hle : y ≤ᵐ[P] i + j := by
    filter_upwards [hi] with ω hω
    have hd : 0 < cellPrice W B 1 ω := Real.exp_pos _
    have he : cellPrice W B 1 ω ^ t = i ω := by
      unfold i cellPrice
      rw [← Real.exp_mul,one_mul,mul_comm]
    have h := translated_cost (u:=U) hd hγ hγ' (fun p => hu _) ω hω
    rw [show cellPrice W B 1 ω ^ ((1-γ)⁻¹) = i ω from he] at h
    exact h
  have ii : Integrable i P := price_integrable W B hB t
  have iy : Integrable y P := by
    have mp : Measurable (cellPrice W B 1) := by
      unfold cellPrice cellVariable
      exact (measurable_const.mul (((unit_meas B).comp (total_meas W)).sub_const _)).exp
    have my : Measurable y := mp.mul (mb.comp (mg.prodMk (total_meas W)))
    refine (ii.add iq).mono' my.aestronglyMeasurable ?_
    filter_upwards [hle] with ω hω
    have hy : 0 ≤ y ω := mul_nonneg (Real.exp_pos _).le (hb _)
    rwa [Real.norm_of_nonneg hy]
  obtain ⟨ih,eh⟩ := conditional_formula W B hB hg mb hb iy
  refine ⟨(section_shift W B hB hg mu hi).mono
    (fun ω hω => section_less mv hv hγ hγ' ω hω),ih,?_⟩
  have hj := condExp_mono (m:=F 0) iy (ii.add iq) hle
  filter_upwards [hj,condExp_add ii iq (F 0),price_cond W B hB hs t,eh] with ω h1 h2 h3 h4
  change P[shifted W g B f | F 0] ω ≤ gaussianPrice t + P[j | F 0] ω
  rw [h4]
  apply h1.trans
  rw [h2,Pi.add_apply]
  exact le_of_eq (congrArg (fun x => x + P[j | F 0] ω) h3)

end DotCM.Mix
#check @DotCM.Mix.tilted_upper
#print axioms DotCM.Mix.tilted_upper
