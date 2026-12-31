import Unified.Theory09.Quadratic
import Unified.Theory09.StoppedSharp

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator

def mass (μ : Measure ℝ) : ℝ := μ.real univ
def atom (b y : ℝ) : Measure ℝ := ENNReal.ofReal b • Measure.dirac y
def normLaw (μ : Measure ℝ) : Measure ℝ := ENNReal.ofReal (mass μ)⁻¹ • μ
def lin (μ : Measure ℝ) (g : ℝ → ℝ) := ∫ t, g t ∂μ
def quad (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) := ∫ t, ∫ r, K t r ∂μ ∂μ

theorem addAtom_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Integrable g μ) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    lin (μ + atom b y) g = lin μ g + b * g y := by
  have hi : Integrable g (atom b y) := (integrable_dirac (f := g) (a := y) (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold lin atom at *
  rw [integral_add_measure hg hi, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hb]
  rfl

theorem normLaw_lin (μ : Measure ℝ) (g : ℝ → ℝ) :
    lin (normLaw μ) g = lin μ g / mass μ := by
  rw [normLaw,lin,lin,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (show 0 ≤ mass μ from ENNReal.toReal_nonneg))]
  simp [div_eq_mul_inv, mul_comm]

theorem normLaw_quad (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) :
    quad (normLaw μ) K = quad μ K / mass μ ^ 2 := by
  unfold normLaw quad
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (show 0 ≤ mass μ from ENNReal.toReal_nonneg))]
  simp only [smul_eq_mul, integral_const_mul, div_eq_mul_inv]
  rw [pow_two,mul_inv_rev]
  ring

theorem mass_addAtom (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    mass (μ + atom b y) = mass μ + b := by
  have h := addAtom_integral μ (g := fun _ => (1:ℝ)) (integrable_const _) y hb
  simpa [mass,lin] using h

theorem quad_addAtom (μ : Measure ℝ) [IsFiniteMeasure μ]
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hbound : ∀ x y, ‖K x y‖ ≤ 1) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    quad (μ + atom b y) K = quad μ K + b * lin μ (fun r => K r y) +
      b * lin μ (K y) + b ^ 2 * K y y := by
  let L := fun x => lin μ (K x)
  let V := fun x => K x y
  have hKm (x : ℝ) : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  have hV : Measurable V := hK.comp (measurable_id.prodMk measurable_const)
  have hKi (x : ℝ) : Integrable (K x) μ :=
    Integrable.of_bound (hKm x).aestronglyMeasurable 1 (Eventually.of_forall (hbound x))
  have hVi : Integrable V μ :=
    Integrable.of_bound hV.aestronglyMeasurable 1 (Eventually.of_forall fun x => hbound x y)
  have hLm : Measurable L := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hLi : Integrable L μ := by
    apply Integrable.of_bound hLm.aestronglyMeasurable (mass μ)
    filter_upwards with x
    calc
      ‖L x‖ ≤ ∫ r, ‖K x r‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := integral_mono_of_nonneg
          (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) (Eventually.of_forall (hbound x))
      _ = mass μ := by simp [mass]
  have h (x : ℝ) : lin (μ + atom b y) (K x) = L x + b * V x :=
    addAtom_integral μ (hKi x) y hb
  change lin (μ + atom b y) (fun x => lin (μ + atom b y) (K x)) = _
  simp_rw [h]
  have hsum : Integrable (fun x => L x + b*V x) μ := hLi.add (hVi.const_mul b)
  rw [addAtom_integral μ hsum y hb]
  simp only [lin]
  rw [integral_add hLi (hVi.const_mul b),integral_const_mul]
  change (quad μ K + b*lin μ V) + b*(lin μ (K y)+b*K y y) = _
  unfold lin V
  ring

/-- All four original functionals for an arbitrary finite weighted law in the
shape coordinate. No density is imposed, including at atomic start states. -/
def shapeTests (B g : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (μ : Measure ℝ) : Fin 4 → ℝ :=
  if mass μ = 0 then fun _ => 0 else ![
    mass μ * B (mass μ),
    mass μ * B (mass μ) * lin (normLaw μ) g,
    mass μ * B (mass μ) * quad (normLaw μ) K,
    ∫ r in 0..mass μ, B r]

theorem shapeTests_zero (B g : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    {μ : Measure ℝ} (hz : mass μ = 0) :
    shapeTests B g K μ = fun _ => 0 := by simp [shapeTests,hz]

/-- Literal probability-law tests after one nonnegative weighted atom. The
positive base mass can be arbitrary, so no finite-moment premise is imposed. -/
theorem shapeTests_atom (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hz : 0 < mass μ) (B : ℝ → ℝ) {g : ℝ → ℝ} (hg : Integrable g μ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hbound : ∀ x y, ‖K x y‖ ≤ 1) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    let z := mass μ + b
    shapeTests B g K (μ + atom b y) = ![
      z * B z,
      B z * (lin μ g + b*g y),
      B z * (quad μ K + b * lin μ (fun r => K r y) + b * lin μ (K y) + b^2*K y y) / z,
      ∫ r in 0..z, B r] := by
  dsimp only
  rw [shapeTests,mass_addAtom μ y hb,ite_eq_right (add_pos_of_pos_of_nonneg hz hb).ne',
    normLaw_lin,normLaw_quad,addAtom_integral μ hg y hb,quad_addAtom μ hK hbound y hb]
  rw [mass_addAtom μ y hb]
  funext i
  fin_cases i <;> simp
  · field_simp [(add_pos_of_pos_of_nonneg hz hb).ne']
  · field_simp [(add_pos_of_pos_of_nonneg hz hb).ne']


/-- Smooth scalar representatives of the four atom-added tests, with signed
argument solely for differentiating at zero. The measure identity above gives
their interpretation for all nonnegative added weighted masses. -/
def atomCurve (B : ℝ → ℝ) (z L Q g S k : ℝ) (r : ℝ) : Fin 4 → ℝ :=
  ![(z+r)*B (z+r), B (z+r)*(L+r*g),
    B (z+r)*(Q+r*S+r^2*k)/(z+r), ∫ v in 0..z+r, B v]

theorem atomCurve_actual (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < mass μ)
    (B : ℝ → ℝ) {g : ℝ → ℝ} (hg : Integrable g μ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hbound : ∀ x y, ‖K x y‖ ≤ 1) (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    shapeTests B g K (μ + atom r y) =
      atomCurve B (mass μ) (lin μ g) (quad μ K) (g y)
      (lin μ (fun x => K x y) + lin μ (K y)) (K y y) r := by
  rw [shapeTests_atom μ hz B hg hK hbound y hr]
  funext i
  fin_cases i <;> simp [atomCurve]
  ring

/-- Exact first derivatives in the weighted atom size for the three
instantaneous tests. The primitive is handled by the fundamental theorem. -/
theorem curve_first {B B' : ℝ → ℝ} {z L Q g S k r : ℝ} (hz : z+r ≠ 0)
    (hB : HasDerivAt B (B' (z+r)) (z+r)) :
    HasDerivAt (fun t => atomCurve B z L Q g S k t 0)
      (B (z+r)+(z+r)*B' (z+r)) r ∧
    HasDerivAt (fun t => atomCurve B z L Q g S k t 1)
      (B' (z+r)*(L+r*g)+B (z+r)*g) r ∧
    HasDerivAt (fun t => atomCurve B z L Q g S k t 2)
      ((B' (z+r)*(Q+r*S+r^2*k)+B (z+r)*(S+2*r*k))/(z+r) -
       B (z+r)*(Q+r*S+r^2*k)/(z+r)^2) r := by
  have hZ : HasDerivAt (fun t : ℝ => z+t) 1 r := by
    simpa using (hasDerivAt_id r).const_add z
  have hP : HasDerivAt (fun t : ℝ => L+t*g) g r := by
    simpa using ((hasDerivAt_id r).mul_const g).const_add L
  have hQ : HasDerivAt (fun t : ℝ => Q+t*S+t^2*k) (S+2*r*k) r := by
    convert (((hasDerivAt_id r).mul_const S).const_add Q).add
      (((hasDerivAt_id r).pow 2).mul_const k) using 1
    · ext t; simp
    · simp
  have hC : HasDerivAt (fun t : ℝ => B (z+t)) (B' (z+r)) r := by
    simpa [Function.comp_def] using hB.comp r hZ
  refine ⟨?_,?_,?_⟩
  · convert hZ.mul hC using 1
    · ext t; simp [atomCurve]
    · simp
  · convert hC.mul hP using 1
    ext t; simp [atomCurve]
  · convert (hC.mul hQ).div hZ hz using 1
    · ext t
      simp [atomCurve]
    · simp only [Pi.mul_apply]
      field_simp

theorem curve_primitive_first {B : ℝ → ℝ} {z L Q g S k r : ℝ}
    (hI : IntervalIntegrable B volume 0 (z+r))
    (hM : StronglyMeasurableAtFilter B (𝓝 (z+r)) volume)
    (hC : ContinuousAt B (z+r)) :
    HasDerivAt (fun t => atomCurve B z L Q g S k t 3) (B (z+r)) r := by
  have hZ : HasDerivAt (fun t : ℝ => z+t) 1 r := by
    simpa using (hasDerivAt_id r).const_add z
  have h := (intervalIntegral.integral_hasDerivAt_right hI hM hC).comp r hZ
  simpa [atomCurve,Function.comp_def] using h


/-- Derivatives of B(z+r)/(z+r) required for the quadratic directional
second variation, with no restriction on the sign of B. -/
theorem quotient_jets {B B' B'' : ℝ → ℝ} {z r : ℝ}
    (hz : z+r ≠ 0) (hB : HasDerivAt B (B' (z+r)) (z+r))
    (hB' : HasDerivAt B' (B'' (z+r)) (z+r)) :
    HasDerivAt (fun t => B (z+t)/(z+t))
      (B' (z+r)/(z+r)-B (z+r)/(z+r)^2) r ∧
    HasDerivAt (fun t => B' (z+t)/(z+t)-B (z+t)/(z+t)^2)
      (B'' (z+r)/(z+r)-2*B' (z+r)/(z+r)^2+2*B (z+r)/(z+r)^3) r := by
  have hZ : HasDerivAt (fun t : ℝ => z+t) 1 r := by
    simpa using (hasDerivAt_id r).const_add z
  have h₀ : HasDerivAt (fun t => B (z+t)) (B' (z+r)) r := by
    simpa [Function.comp_def] using hB.comp r hZ
  have h₁ : HasDerivAt (fun t => B' (z+t)) (B'' (z+r)) r := by
    simpa [Function.comp_def] using hB'.comp r hZ
  refine ⟨?_,?_⟩
  · convert h₀.div hZ hz using 1
    field_simp
  · convert (h₁.div hZ hz).sub (h₀.div (hZ.pow 2) (pow_ne_zero _ hz)) using 1
    simp only [Pi.pow_apply,mul_one]
    field_simp
    ring

/-- All four second directional derivatives at zero added mass, where the
first derivative is taken from the smooth representative. The actual
nonnegative-atom identity then gives the same right derivatives. -/
theorem curve_second {B B' B'' : ℝ → ℝ} {z L Q g S k : ℝ} (hz : 0 < z)
    (hB : ∀ v, 0 < v → HasDerivAt B (B' v) v)
    (hB' : HasDerivAt B' (B'' z) z)
    (hI : ∀ v, 0 < v → IntervalIntegrable B volume 0 v)
    (hM : ∀ v, 0 < v → StronglyMeasurableAtFilter B (𝓝 v) volume) :
    HasDerivAt (deriv (fun t => atomCurve B z L Q g S k t 0))
      (2 * B' z + z * B'' z) 0 ∧
    HasDerivAt (deriv (fun t => atomCurve B z L Q g S k t 1))
      (B'' z * L + 2 * B' z * g) 0 ∧
    HasDerivAt (deriv (fun t => atomCurve B z L Q g S k t 2))
      ((B'' z/z-2*B' z/z^2+2*B z/z^3)*Q+
        2*(B' z/z-B z/z^2)*S + 2*(B z/z)*k) 0 ∧
    HasDerivAt (deriv (fun t => atomCurve B z L Q g S k t 3))
      (B' z) 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < z+t := by
    have hc : Continuous (fun t : ℝ => z+t) := continuous_const.add continuous_id
    have ho : IsOpen {t : ℝ | 0 < z+t} := (show IsOpen (Ioi (0:ℝ)) from isOpen_Ioi).preimage hc
    exact ho.mem_nhds (by simpa using hz)
  have hZ : HasDerivAt (fun t : ℝ => z+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add z
  have h₀ : HasDerivAt (fun t => B (z+t)) (B' z) 0 := by
    have h : HasDerivAt B (B' z) (z+0) := by simpa using hB z hz
    simpa [Function.comp_def] using h.comp 0 hZ
  have h₁ : HasDerivAt (fun t => B' (z+t)) (B'' z) 0 := by
    have h : HasDerivAt B' (B'' z) (z+0) := by simpa using hB'
    simpa [Function.comp_def] using h.comp 0 hZ
  have hP : HasDerivAt (fun t : ℝ => L+t*g) g 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const g).const_add L
  have hQ : HasDerivAt (fun t : ℝ => Q+t*S+t^2*k) S 0 := by
    convert (((hasDerivAt_id (0:ℝ)).mul_const S).const_add Q).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const k) using 1
    · ext t; simp
    · simp
  have hD : HasDerivAt (fun t : ℝ => S+2*t*k) (2*k) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const k).const_add S using 1
    · ext t; simp
    · ring
  obtain ⟨hC,hC'⟩ := quotient_jets (z := z) (r := 0) (B := B) (B' := B')
    (B'' := B'') (by simpa using hz.ne') (by simpa using hB z hz) (by simpa using hB')
  have hC₀ : HasDerivAt (fun t => B (z+t)/(z+t)) (B' z/z-B z/z^2) 0 := by simpa using hC
  have hC₁ : HasDerivAt (fun t => B' (z+t)/(z+t)-B (z+t)/(z+t)^2)
      (B'' z/z-2*B' z/z^2+2*B z/z^3) 0 := by simpa using hC'
  refine ⟨?_,?_,?_,?_⟩
  · have hd : HasDerivAt (fun t => B (z+t)+(z+t)*B' (z+t)) (2*B' z+z*B'' z) 0 := by
      convert h₀.add (hZ.mul h₁) using 1
      simp
      ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [hpos] with t ht
    exact (curve_first ht.ne' (hB (z+t) ht)).1.deriv
  · have hd : HasDerivAt (fun t => B' (z+t)*(L+t*g)+B (z+t)*g)
        (B'' z*L+2*B' z*g) 0 := by
      convert (h₁.mul hP).add (h₀.mul_const g) using 1
      simp
      ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [hpos] with t ht
    exact (curve_first ht.ne' (hB (z+t) ht)).2.1.deriv
  · have hd : HasDerivAt (fun t =>
        (B' (z+t)/(z+t)-B (z+t)/(z+t)^2)*(Q+t*S+t^2*k) +
        (B (z+t)/(z+t))*(S+2*t*k))
        ((B'' z/z-2*B' z/z^2+2*B z/z^3)*Q+
        2*(B' z/z-B z/z^2)*S+2*(B z/z)*k) 0 := by
      convert (hC₁.mul hQ).add (hC₀.mul hD) using 1
      simp
      ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [hpos] with t ht
    rw [(curve_first (L := L) (Q := Q) (g := g) (S := S) (k := k) ht.ne' (hB (z+t) ht)).2.2.deriv]
    field_simp [ht.ne']
    ring
  · apply h₀.congr_of_eventuallyEq
    filter_upwards [hpos] with t ht
    exact (curve_primitive_first (L := L) (Q := Q) (g := g) (S := S) (k := k)
      (hI (z+t) ht) (hM (z+t) ht) (hB (z+t) ht).continuousAt).deriv

#print axioms quotient_jets
#print axioms curve_second

#print axioms atomCurve_actual
#print axioms curve_first
#print axioms curve_primitive_first

#print axioms shapeTests_atom
#print axioms shapeTests_zero
end Unified.DotTakeover.ShapeGenerator
