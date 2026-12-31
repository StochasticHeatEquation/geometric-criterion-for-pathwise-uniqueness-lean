import Unified.DotTakeover.ShapeRemainder

open MeasureTheory Set Filter Polynomial
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform
open Unified.Theory09

def DDsharp (x₀ β : ℝ) (P : ℝ[X]) (z : ℝ) :=
  ((((2-β)*x₀)^2)*Bsharp x₀ β (ShapeTransform.D (ShapeTransform.D P)) z-
    ((2-β)*x₀)*Bsharp x₀ β (ShapeTransform.D P) z)/z^2

theorem DDsharp_meas {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) :
    Measurable (DDsharp x₀ β P) := by
  exact ((measurable_const.mul (Bsharp_regular hx hβ (ShapeTransform.D (ShapeTransform.D P))).2.1).sub
    (measurable_const.mul (Bsharp_regular hx hβ (ShapeTransform.D P)).2.1)).div (measurable_id.pow_const 2)

theorem DDsharp_eq_deriv {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    DDsharp x₀ β P z = deriv (deriv (Bsharp x₀ β P)) z := by
  obtain ⟨hx',hβ'⟩ := admissible_kernel_rectangle hx hβ
  exact (sharp_deriv2 hx' hβ' (certificateScale_pos hx' hβ') hz P).deriv.symm

def secondAtZero (B D DD : ℝ → ℝ) (z L Q g S : ℝ) : Fin 4 → ℝ :=
  ![2*D z+z*DD z,DD z*L+2*D z*g,
    (DD z/z-2*D z/z^2+2*B z/z^3)*Q + 2*(D z/z-B z/z^2)*S + 2*(B z/z),D z]

theorem secondAtZero_eq {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) {z : ℝ} (hz : 0 < z)
    (L Q g S : ℝ) (i : Fin 4) :
    secondAtZero (Bsharp x₀ β P) (Dsharp x₀ β P) (DDsharp x₀ β P) z L Q g S i =
      curveSecond (Bsharp x₀ β P) z L Q g S 1 0 i := by
  fin_cases i <;> simp [secondAtZero,curveSecond,Dsharp_eq_deriv hx hβ P hz,DDsharp_eq_deriv hx hβ P hz]

theorem secondAtZero_meas {Ω : Type*} [MeasurableSpace Ω] {B D DD : ℝ → ℝ}
    (hB : Measurable B) (hD : Measurable D) (hDD : Measurable DD)
    {z L Q g S : Ω → ℝ} (hz : Measurable z) (hL : Measurable L) (hQ : Measurable Q)
    (hg : Measurable g) (hS : Measurable S) (i : Fin 4) :
    Measurable (fun p => secondAtZero B D DD (z p) (L p) (Q p) (g p) (S p) i) := by
  have hB' := hB.comp hz
  have hD' := hD.comp hz
  have hDD' := hDD.comp hz
  fin_cases i
  · change Measurable (fun p => 2*D (z p)+z p*DD (z p))
    exact (measurable_const.mul hD').add (hz.mul hDD')
  · change Measurable (fun p => DD (z p)*L p+2*D (z p)*g p)
    exact (hDD'.mul hL).add ((measurable_const.mul hD').mul hg)
  · change Measurable (fun p => (DD (z p)/z p-2*D (z p)/(z p)^2+2*B (z p)/(z p)^3)*Q p+
      2*(D (z p)/z p-B (z p)/(z p)^2)*S p+2*(B (z p)/z p))
    exact (((((hDD'.div hz).sub ((measurable_const.mul hD').div (hz.pow_const 2))).add
      ((measurable_const.mul hB').div (hz.pow_const 3))).mul hQ).add
      ((measurable_const.mul ((hD'.div hz).sub (hB'.div (hz.pow_const 2)))).mul hS)).add
      (measurable_const.mul (hB'.div hz))
  · exact hD'

def densitySecond {Ω : Type*} (u : Paths.Field Ω) (x₀ β : ℝ) (B : ℝ[X])
    (c h k x : ℝ) (i : Fin 4) (p : (Ω × ℝ) × ℝ) :=
  let w := weight h k x
  let z := weightedMass u w p.1
  let l := leftL u w c h x p.1
  let q := leftQ u w c h x p.1
  let g := originalG (shapeCoordinate c h x p.2)
  let s := leftS u w c h x p
  w p.2 ^ 2 * secondAtZero (Bsharp x₀ β B) (Dsharp x₀ β B) (DDsharp x₀ β B) z l q g s i

theorem densitySecond_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) (c h k x : ℝ) (hh : 0 < h) (i : Fin 4) :
    Measurable (densitySecond u x₀ β B c h k x i) := by
  have hw := weight_measurable hh k x
  have hz : Measurable (fun p : (Ω × ℝ) × ℝ => weightedMass u (weight h k x) p.1) :=
    (weightedMass_measurable hu hw).comp measurable_fst
  have hL : Measurable (fun p : (Ω × ℝ) × ℝ => leftL u (weight h k x) c h x p.1) :=
    (leftL_meas hu hw c h x).comp measurable_fst
  have hQ : Measurable (fun p : (Ω × ℝ) × ℝ => leftQ u (weight h k x) c h x p.1) :=
    (leftQ_meas hu hw c h x).comp measurable_fst
  have hg : Measurable (fun p : (Ω × ℝ) × ℝ => originalG (shapeCoordinate c h x p.2)) :=
    originalG_meas.comp ((coordinate_measurable c h x).comp measurable_snd)
  have hS := leftS_meas hu hw c h x
  have hW : Measurable (fun p : (Ω × ℝ) × ℝ => weight h k x p.2 ^ 2) := (hw.comp measurable_snd).pow_const 2
  exact hW.mul (secondAtZero_meas (Bsharp_regular hx hβ B).2.1
    (Dsharp_meas hx hβ B) (DDsharp_meas hx hβ B) hz hL hQ hg hS i)

def actualSecond {Ω : Type*} (X : Paths.Process Ω) (x₀ β : ℝ) (B : ℝ[X])
    (c h k x : ℝ) (i : Fin 4) (p : (Ω × ℝ) × ℝ) :=
  let μ := preState X p.1
  let f := fun b => shapeTests (Bsharp x₀ β B) originalG originalK
    (weightedLaw c h k x ((μ : Measure ℝ)+atom b p.2)) i
  derivWithin (fun b => derivWithin f (Ici 0) b) (Ici 0) 0

theorem actualSecond_ae_density {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) (c h k x : ℝ) (hh : 0 < h)
    (hz : ∀ᵐ p ∂stopped P σ, 0 < weightedMass u (weight h k x) p) (i : Fin 4) :
    actualSecond X x₀ β B c h k x i =ᵐ[(stopped P σ).prod (volume : Measure ℝ)]
      densitySecond u x₀ β B c h k x i := by
  have hp := Measure.quasiMeasurePreserving_fst (μ := stopped P σ) (ν := (volume : Measure ℝ))
  filter_upwards [hp.ae (actual_left_pairings H σ c h k x hh),hp.ae hz] with p hP hZ
  let μ := (preState X p.1 : Measure ℝ)
  let law := weightedLaw c h k x μ
  let y := p.2
  let w := weight h k x
  let z := weightedMass u w p.1
  let g := originalG (shapeCoordinate c h x y)
  let l := leftL u w c h x p.1
  let q := leftQ u w c h x p.1
  let s := leftS u w c h x p
  obtain ⟨hmass,hLin,hQuad⟩ := hP
  have hZ' : 0 < mass law := by rw [hmass]; exact hZ
  have hL : lin law originalG = l := hLin originalG originalG_meas
  have hQ : quad law originalK = q := hQuad originalK originalK_meas
  have hS : lin law (fun t => originalK t (shapeCoordinate c h x y)) +
      lin law (originalK (shapeCoordinate c h x y)) = s := by
    have h₁ : Measurable (fun t => originalK t (shapeCoordinate c h x y)) := by
      change Measurable (Function.uncurry originalK ∘ fun t : ℝ => (t,shapeCoordinate c h x y))
      exact originalK_meas.comp (measurable_id.prodMk measurable_const)
    have h₂ : Measurable (originalK (shapeCoordinate c h x y)) := by
      change Measurable (Function.uncurry originalK ∘ fun t : ℝ => (shapeCoordinate c h x y,t))
      exact originalK_meas.comp (measurable_const.prodMk measurable_id)
    have hl := hLin _ h₁
    have hr := hLin _ h₂
    change lin law (fun t => originalK t (shapeCoordinate c h x y)) = _ at hl
    change lin law (originalK (shapeCoordinate c h x y)) = _ at hr
    rw [hl,hr]; rfl
  have hD := (physical_right_second hx hβ B c h k x y hh μ hZ' i).derivWithin
    (uniqueDiffWithinAt_Ici 0)
  change actualSecond X x₀ β B c h k x i p = w y^2*curveSecond (Bsharp x₀ β B)
    (mass law) (lin law originalG) (quad law originalK) g
    (lin law (fun t => originalK t (shapeCoordinate c h x y)) + lin law (originalK (shapeCoordinate c h x y))) 1 0 i at hD
  rw [hmass,hL,hQ,hS,← secondAtZero_eq hx hβ B hZ] at hD
  exact hD

/-- Actual Gaussian second right derivative of all four original finite
measure atom tests, weighted by the exact u^(2γ) rate, is integrable through
the same common stop. The factor two covariance is already represented by
F''(0), not half of it. -/
theorem gaussian_all_four_second_integrable {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : SheTheorem.WhiteNoise P F} {γ a h : ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (hh : a ≤ h)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X])
    (c k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) (i : Fin 4) :
    let j := 2*γ
    let σ := shapeStop X u a j n T t
    let ν := (stopped P σ).prod (volume : Measure ℝ)
    Integrable (fun p => rate u j p * actualSecond X x₀ β B c h k x i p) ν := by
  intro j σ ν
  let w := weight h k x
  let J := actualSecond X x₀ β B c h k x i
  have ht := ha.trans_le hh
  have hw := weight_nonneg ht k x
  have hz := (shape_coefficients S.paths ha hh j k x hn T t).1
  have hp := Measure.quasiMeasurePreserving_fst (μ := stopped P σ) (ν := (volume : Measure ℝ))
  have hJM : AEStronglyMeasurable J ν := by
    have he := actualSecond_ae_density S.paths σ hx₀ hβ B c h k x ht hz i
    exact (densitySecond_meas S.paths.predictable hx₀ hβ B c h k x ht i).aestronglyMeasurable.congr he.symm
  obtain ⟨_,_,_,M,hM,hB⟩ := Bsharp_regular hx₀ hβ B
  obtain ⟨d,W₀,hd,hW,hwin⟩ := stopped_window S.paths ha hh j |x| k hn T t
  obtain ⟨_,U,_,hU,hwb⟩ := weight_window ha hh |x| k
  have hbound : ∀ᵐ p ∂ν, abs (J p) ≤ U^2*(15*M/d) := by
    filter_upwards [hp.ae hwin,hp.ae (stopped_left S.paths σ)] with p hwinP hlP
    let law := (preState X p.1 : Measure ℝ)
    let nu := weightedLaw c h k x law
    let z := mass nu
    let g := originalG (shapeCoordinate c h x p.2)
    let L := lin nu originalG
    let Q := quad nu originalK
    let C := lin nu (fun t => originalK t (shapeCoordinate c h x p.2)) + lin nu (originalK (shapeCoordinate c h x p.2))
    have hzEq : z = weightedMass u w p.1 := by
      change mass (weightedLaw c h k x law) = _
      rw [weightedLaw_mass c h k x ht]
      exact (hlP w).symm
    have hzmin : d ≤ z := by rw [hzEq]; exact (hwinP h ⟨hh,le_rfl⟩ x le_rfl).1.1
    have hzpos := hd.trans_le hzmin
    let _ : IsFiniteMeasure nu := weightedLaw_finite c h k x ht law
    have hL : abs L ≤ z := lin_unit_bound nu originalG_bound
    have hQ : abs Q ≤ z^2 := quad_unit_bound nu originalK_bound
    have hg : abs g ≤ 1 := by simpa [g,Real.norm_eq_abs] using originalG_bound (shapeCoordinate c h x p.2)
    have hC : abs C ≤ 2*z := by
      unfold C
      refine (abs_add_le _ _).trans ?_
      have h₁ := lin_unit_bound nu (fun t => originalK_bound t (shapeCoordinate c h x p.2))
      have h₂ := lin_unit_bound nu (originalK_bound (shapeCoordinate c h x p.2))
      change abs (lin nu (fun t => originalK t (shapeCoordinate c h x p.2))) ≤ z at h₁
      change abs (lin nu (originalK (shapeCoordinate c h x p.2))) ≤ z at h₂
      linarith
    have hzjet := (curve_jet_bounds (Bsharp x₀ β B) (z := z) (r := 0) hM hzpos le_rfl hL hQ hg hC
      (by norm_num : abs (1:ℝ) ≤ 1) (by simpa using (hB z hzpos).1)
      (by simpa using (hB z hzpos).2.1) (by simpa using (hB z hzpos).2.2) i).2
    have hD := (physical_right_second hx₀ hβ B c h k x p.2 ht law hzpos i).derivWithin (uniqueDiffWithinAt_Ici 0)
    change J p = w p.2^2*curveSecond (Bsharp x₀ β B) z L Q g C 1 0 i at hD
    rw [hD,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hw' : w p.2^2 ≤ U^2 := pow_le_pow_left₀ (hw p.2) (hwb h ⟨hh,le_rfl⟩ x le_rfl p.2).2 2
    have hj' : abs (curveSecond (Bsharp x₀ β B) z L Q g C 1 0 i) ≤ 15*M/d := by
      exact (by simpa using hzjet : abs (curveSecond (Bsharp x₀ β B) z L Q g C 1 0 i) ≤ 15*M/z).trans
        (div_le_div_of_nonneg_left (by positivity) hd hzmin)
    exact mul_le_mul hw' hj' (abs_nonneg _) (sq_nonneg _)
  have hu := shape_clock S.paths ha j n T t
  refine (hu.const_mul (U^2*(15*M/d))).mono' (hu.aestronglyMeasurable.mul hJM) ?_
  filter_upwards [hbound,Eventually.of_forall (rate_nonneg u j)] with p hb hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,mul_comm (U^2*(15*M/d))]
  exact mul_le_mul_of_nonneg_left hb hp

#print axioms actualSecond_ae_density
#print axioms gaussian_all_four_second_integrable
end Unified.DotTakeover.ShapeGenerator
