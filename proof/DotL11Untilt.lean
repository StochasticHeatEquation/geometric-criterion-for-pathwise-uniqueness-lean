import DotL11TiltRate

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a b C s v A : ℝ} {p z g : ℝ → Ω → ℝ}
  {M : ℝ≥0 → Ω → ℝ}
set_option maxHeartbeats 1600000

open Unified.Laplace30.Coarse

/-- Conditional Fubini for the signed price. The future endpoint is earlier in
the backwards parameter. -/
theorem Rate.pair (h : Rate F a b C p) (hm : Martingale M F P)
    (hv : v ∈ Icc a b) (hsv : s ≤ v)
    (hi : Integrable (fun ω => slope b p v ω * M (clock b s) ω) P)
    (hz : ∀ᵐ ω ∂P, z v ω = Real.exp (primitive b p v ω) * M (clock b v) ω)
    (hg : ∀ ω, g v ω = z v ω * p v ω) :
    (∫ ω, slope b p v ω * M (clock b s) ω ∂P) = ∫ ω, g v ω ∂P := by
  have hle : clock b v ≤ clock b s := Real.toNNReal_mono (sub_le_sub_left hsv b)
  have hc := hm.condExp_ae_eq hle
  have hw : Measurable[F (clock b v)] (slope b p v) :=
    (h.accrued v hv).exp.mul (h.past v hv)
  have hd := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hi
    (hm.integrable (clock b s))
  change (∫ ω, (slope b p v * M (clock b s)) ω ∂P) = _
  rw [← integral_condExp (F.le (clock b v))]
  apply integral_congr_ae
  filter_upwards [hd,hc,hz] with ω h₁ h₂ h₃
  rw [h₁,Pi.mul_apply,h₂,hg,h₃,slope]
  ring

theorem Rate.remove (h : Rate F a b C p) (hm : Martingale M F P)
    (hz : ∀ v ∈ Icc a b, ∀ᵐ ω ∂P,
      z v ω = Real.exp (primitive b p v ω) * M (clock b v) ω)
    (hg : ∀ v ω, g v ω = z v ω * p v ω)
    (hi : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc a b)).prod P))
    (h0 : ∀ᵐ ω ∂P, z b ω = A) :
    OrdinaryDecomposition P a b A z g := by
  have heart (s : ℝ) (hs : s ∈ Icc a b) :
      ∃ Y : Ω → ℝ, Integrable Y P ∧ (∫ ω, Y ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P, z s ω = A + Y ω + ∫ v in Ioc s b, g v ω := by
    let t := clock b s
    let u := fun v ω => slope b p v ω * M t ω
    let J (f : ℝ → Ω → ℝ) (ω) := ∫ v in Ioc s b, f v ω
    have hsub : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc_left hs.1
    have hu : Integrable (Function.uncurry u)
        (((volume : Measure ℝ).restrict (Ioc s b)).prod P) :=
      h.aux_int hs (hm.integrable t)
    have hi' : Integrable (Function.uncurry g)
        (((volume : Measure ℝ).restrict (Ioc s b)).prod P) :=
      hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hu' : Integrable (J u) P := hu.integral_prod_right
    have hg' : Integrable (J g) P := hi'.integral_prod_right
    have hj : (∫ ω, J u ω ∂P) = ∫ ω, J g ω ∂P := by
      unfold J
      rw [← integral_integral_swap hu,← integral_integral_swap hi']
      apply integral_congr_ae
      filter_upwards [hu.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with v hiy hv
      have hv' : v ∈ Icc a b := ⟨hs.1.trans hv.1.le,hv.2⟩
      exact h.pair hm hv' hv.1.le hiy (hz v hv') (hg v)
    have ha : (∫ ω, M t ω ∂P) = A := by
      have hmt := hm.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
      rw [setIntegral_univ,setIntegral_univ] at hmt
      have hb : M 0 =ᵐ[P] fun _ => A := by
        filter_upwards [h0,hz b ⟨hs.1.trans hs.2,le_rfl⟩] with ω hω hw
        simpa [primitive,clock] using hw.symm.trans hω
      rw [← hmt,integral_congr_ae hb,integral_const]
      simp
    refine ⟨fun ω => M t ω - A + J u ω - J g ω,
      (((hm.integrable t).sub (integrable_const A)).add hu').sub hg',?_,?_⟩
    · have hmt : Integrable (fun ω => M t ω - A) P := (hm.integrable t).sub (integrable_const A)
      have hmu : Integrable (fun ω => M t ω - A + J u ω) P := hmt.add hu'
      rw [integral_sub hmu hg',integral_add hmt hu',
        integral_sub (hm.integrable t) (integrable_const A),ha,hj,integral_const]
      simp
    filter_upwards [hz s hs] with ω hw
    have hcost : ∫ v in Ioc s b, |p v ω| ≤ C :=
      (setIntegral_mono_set (h.full ω).abs (ae_of_all _ fun _ => abs_nonneg _)
        (ae_of_all _ fun _ hv => hsub hv)).trans (h.cost ω)
    have he : J u ω = (Real.exp (primitive b p s ω)-1) * M t ω := by
      unfold J u slope primitive
      rw [integral_mul_const,signed_exp hs.2 h.nonneg ((h.full ω).mono_set hsub) hcost]
    rw [hw,he]
    change Real.exp (primitive b p s ω) * M t ω =
      A + (M t ω - A + (Real.exp (primitive b p s ω)-1) * M t ω - J g ω) + J g ω
    ring
  refine ⟨hi,?_,heart⟩
  intro s hs
  obtain ⟨Y,hY,_,hy⟩ := heart s hs
  have hi' : Integrable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Ioc s b)).prod P) :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_left hs.1) le_rfl) le_rfl)
  exact (integrable_congr hy).mpr (((integrable_const A).add hY).add hi'.integral_prod_right)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
end
