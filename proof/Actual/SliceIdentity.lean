import Actual.PostMark
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

variable {ν η : Measure Point} [SFinite ν] [SFinite η] {w : Point → ℝ}
    {u : ℝ → ℝ≥0}

theorem slice_combine (hk : 0 < k) (ht : 0 < t) (hm : Measurable u)
    (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hi : Integrable (activeValue w 1 t) ν) (hj : Integrable (activeValue w 1 t) η)
    (hη : ∀ᵐ z ∂η, z.1 ≠ t)
    (he : (fun x => (u x : ℝ)) =ᵐ[volume]
      superpose (initial μ hk) (source hw hi) (source hw hj) t) :
    (post u ν w t).toMeasure = Paths.densityMeasure u + jumpMass ν w t ∧
    ∀ f : ℝ →ᵇ ℝ, (∫ x, f x ∂post u ν w t) =
      combine (initial μ hk) (source hw hi) (source hw hj) f t := by
  let I := initial μ hk
  let N := source hw hi
  let B := source hw hj
  have hu : Integrable fun x => (u x : ℝ) :=
    (((emission_int I t).integral_prod_left.add
      (emission_int N t).integral_prod_left).sub (emission_int B t).integral_prod_left).congr he.symm
  refine ⟨post_coe hw hi ht hu,fun f => ?_⟩
  have hd : (∫ x, (u x : ℝ) * f x) = (∫ x, Limit.density I t x * f x) +
      (∫ x, Limit.density N t x * f x) - (∫ x, Limit.density B t x * f x) := by
    have hs := integral_sub ((density_int I f t).add (density_int N f t)) (density_int B f t)
    simp only [Pi.add_apply] at hs
    rw [← MeasureTheory.integral_add (density_int I f t) (density_int N f t),← hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,superpose,sub_mul,add_mul]
  rw [post_integral hw hi ht hu hm hp f,hd,no_diagonal I f (ae_of_all _ fun _ => ht.ne),
    no_diagonal B f hη,combine,← diagonal N f t]
  change response I f t + _ - response B f t + (∫ z, instant N t z * f (N.y z) ∂ν) =
    response I f t + _ - response B f t
  ring

/-- The two admissible forms are a smooth compact test with its second
derivative, or the total mass with zero drift. -/
def Probe (f g : ℝ →ᵇ ℝ) : Prop :=
  (f = 1 ∧ g = 0) ∨ ∃ (φ : C_c(ℝ,ℝ)) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ),
    f = φ.toBoundedContinuousFunction ∧ g = second φ hφ

omit [SFinite ν] [SFinite η] in
theorem probe_step {ι : Type*} [MeasurableSpace ι] {ρ : Measure ι} [SFinite ρ]
    (I : Pulse ρ) {f g : ℝ →ᵇ ℝ} (h : Probe f g) (r : ℝ) :
    response I f r = accumulated I f r + 1/2 * ∫ s in Ioc 0 r, response I g s := by
  rcases h with ⟨rfl,rfl⟩|⟨φ,hφ,rfl,rfl⟩
  · have hz (s) : response I 0 s = 0 := by
      simp [response,signal,Mild.heat]
    simpa only [hz,integral_zero,mul_zero,add_zero] using one_step I r
  exact response_step I hφ r

theorem combine_eq (hk : 0 < k) (ht : 0 < t) (hw : Measurable w)
    (hi : Integrable (activeValue w 1 t) ν) (hj : Integrable (activeValue w 1 t) η)
    {p : ℝ → ℝ → ℝ}
    (he : ∀ᵐ r ∂volume.restrict (Ioc 0 (t:ℝ)), p r =ᵐ[volume]
      superpose (initial μ hk) (source hw hi) (source hw hj) r)
    {f g : ℝ →ᵇ ℝ} (h : Probe f g) :
    combine (initial μ hk) (source hw hi) (source hw hj) f t =
      (∫ x, HeatStart.evolve μ (1/(k:ℝ)) x * f x) +
      1/2 * (∫ s in Ioc 0 (t:ℝ), ∫ x, p s x * g x) +
      (finiteAt ν w f t - finiteAt η w f t) := by
  let I := initial μ hk
  let N := source hw hi
  let B := source hw hj
  have ht' : (t:ℝ) ∈ Ioc 0 (t:ℝ) := ⟨NNReal.coe_pos.mpr ht,le_rfl⟩
  rw [integral_congr_ae (combine_projection I N B g he)]
  unfold combine
  rw [probe_step I h,probe_step N h,probe_step B h,initial_mass _ _ ht'.1,
    source_mass _ _ ht',source_mass _ _ ht']
  have hs := integral_sub (Integrable.add (response_int I g t)
    (response_int N g t)) (response_int B g t)
  simp only [Pi.add_apply] at hs
  rw [hs,MeasureTheory.integral_add (response_int I g t) (response_int N g t)]
  ring

end SHEClosed.Actual.Slice
