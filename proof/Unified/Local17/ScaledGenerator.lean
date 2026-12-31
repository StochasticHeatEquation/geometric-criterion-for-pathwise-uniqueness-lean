import Unified.Local17.ScaledOccupation
/- Source replay 24c8b2aa ScaledGenerator, with Local17's focus and exponent. -/

/- The parameter in smoothing is a standard deviation. Rescaling a
width w to sqrt(s)*w may exceed one, so first derive the differential
identity at every positive width from the pinned balance formula. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Resolve
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace Unified.Local17.Rescale
open Physical (focus)

variable {a j k s l E : ℝ} {R I V : Law}

noncomputable def allWidths (R I V : Law) (a j l E : ℝ) : Prop :=
  ∀ f : Probe, ∀ w > (0:ℝ), ∀ b : Probe, (∀ y, b.f y = (f.smooth w).f y ^ a) →
    HasDerivWithinAt (fun u => (f.smooth u).result R)
      (2*w*(l*(f.smooth w).result R + E*(f.smooth w).result V -
        (f.smooth w).result I - rate R (f.smooth w) b j)) (Ici w) w

theorem unrestrictedWidths {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {ξ : Ω → State} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {p : Parameters} (sol : Evolution p P F ξ X u)
    (mom : UniformMoments P u p.q) {T : ℝ≥0} (ht : 0 < T) (hl : 0 < l) :
    allWidths (occupation P X T l) (P.map ξ) (P.map (X T)) p.a p.j l (Real.exp (-l*T)) := by
  intro f w hw b hb
  have h := sol.paths
  have hv := Balance.smooth_deriv sol.tilt h f ht hl
    (fun _ _ hr => price_integrable h p.ha p.hj p.hjq.le mom f hr)
    (source_continuous h p.ha p.hj p.hjq.le mom f)
    (source_majorant h p.ha p.hj p.hjq.le mom f) hw
  have he : f.flow (w^2) = f.smooth w := by rw [Probe.flow,Real.sqrt_sq hw.le]
  rw [source_rate h sol.fixed p.hj p.hjq.le mom f b
    (show ∀ x, b.f x = (f.flow (w^2)).f x ^ p.a by rw [he]; exact hb) ht hl.le,he] at hv
  exact hv

theorem rescaledGenerator [IsFiniteMeasure R] (hs : 0 < s) (x : ℝ)
    (bal : k*(a-j)=(3-a)/2) (reg : ∀ᵐ μ ∂R, μ ∈ Shift.regularMeasures)
    (gen : allWidths R I V a j (l/s) E) :
    Generator (rescaledLaw s k x R) (I.map (focus s k x)) (V.map (focus s k x)) a j l E := by
  intro f w hw b hb
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  let c := s^(-k-1/2)
  have hc : 0 < c := by unfold c; positivity
  let d := rescaledProbe hs (c^a) (by positivity) x b
  have hd (y : ℝ) : d.f y = ((pull hs k x f).smooth (r*w)).f y ^ a := by
    rw [← smoothFocus hs k x f w]
    change c^a * b.f ((y-x)/r) = (c * (f.smooth w).f ((y-x)/r))^a
    rw [hb,Real.mul_rpow hc.le ((f.smooth w).pos _)]
  have hv := gen (pull hs k x f) (r*w) (mul_pos hr hw.1) d hd
  have der : HasDerivWithinAt (fun z => r*z) r (Ici w) w := by
    simpa using ((hasDerivAt_id' w).const_mul r).hasDerivWithinAt (s:=Ici w)
  have hcomp := (hv.comp w der (fun _ ht => mul_le_mul_of_nonneg_left ht hr.le)).const_mul s⁻¹
  have e (y : ℝ) : (f.smooth y).result (rescaledLaw s k x R) =
      s⁻¹ * ((pull hs k x f).smooth (r*y)).result R := by
    rw [resultRescaled hs,smoothFocus hs]
  simp_rw [e]
  rw [resultFocus hs,resultFocus hs,rateRescaled hs x bal reg,smoothFocus hs]
  have sq : r*r = s := Real.mul_self_sqrt hs.le
  have alg (A B C D : ℝ) :
      2*w*(l*(s⁻¹*A)+E*B-C-D) =
      s⁻¹*(2*(r*w)*(l/s*A+E*B-C-D)*r) := by
    rw [show l/s*A=l*(s⁻¹*A) by ring,show ∀ U : ℝ,
      s⁻¹*(2*(r*w)*U*r) = s⁻¹*(r*r)*(2*w*U) by intro; ring,sq,inv_mul_cancel₀ hs.ne',one_mul]
  convert hcomp using 1
  · rfl
  · exact alg _ _ _ _

theorem scalingBalance (ha : 0 < a) {γ : ℝ} (hg : γ < 1) :
    Physical.powerIndex a γ * (a-a*γ) = (3-a)/2 := by
  have pos : 0 < a-a*γ := by nlinarith
  unfold Physical.powerIndex
  field_simp

end Unified.Local17.Rescale

#check Unified.Local17.Rescale.allWidths
#print axioms Unified.Local17.Rescale.allWidths
#check Unified.Local17.Rescale.unrestrictedWidths
#print axioms Unified.Local17.Rescale.unrestrictedWidths
#check Unified.Local17.Rescale.rescaledGenerator
#print axioms Unified.Local17.Rescale.rescaledGenerator
#check Unified.Local17.Rescale.scalingBalance
#print axioms Unified.Local17.Rescale.scalingBalance
