import Unified.DotTakeover.ShapeRaw
import Unified.Theory09.Quadratic

open MeasureTheory Set Filter Polynomial
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform
open Unified.Theory09

theorem weightedLaw_lin (c h k x : ℝ) (hh : 0 < h) (μ : Measure ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    lin (weightedLaw c h k x μ) g =
      ∫ y, weight h k x y * g (shapeCoordinate c h x y) ∂μ := by
  unfold lin weightedLaw
  rw [integral_map (coordinate_measurable c h x).aemeasurable hg.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (weight_measurable hh k x).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (weight_nonneg hh k x y),smul_eq_mul]

theorem weightedLaw_quad (c h k x : ℝ) (hh : 0 < h) (μ : Measure ℝ) [IsFiniteMeasure μ] {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) :
    quad (weightedLaw c h k x μ) K =
      ∫ y, weight h k x y * ∫ r, weight h k x r * K (shapeCoordinate c h x y) (shapeCoordinate c h x r) ∂μ ∂μ := by
  let ν := weightedLaw c h k x μ
  let _ : IsFiniteMeasure ν := weightedLaw_finite c h k x hh μ
  have hm : Measurable (fun s => ∫ t, K s t ∂ν) :=
    hK.stronglyMeasurable.integral_prod_right'.measurable
  change lin (weightedLaw c h k x μ) (fun s => ∫ t, K s t ∂ν) = _
  rw [weightedLaw_lin c h k x hh μ hm]
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  exact weightedLaw_lin c h k x hh μ (hK.comp (measurable_const.prodMk measurable_id))

theorem actual_left_pairings {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0)
    (c h k x : ℝ) (hh : 0 < h) :
    ∀ᵐ p ∂stopped P σ,
      let ν := weightedLaw c h k x (preState X p : Measure ℝ)
      let w := weight h k x
      let v := fun y => w y * leftField u p y
      mass ν = weightedMass u w p ∧
      (∀ g : ℝ → ℝ, Measurable g → lin ν g = ∫ y, v y * g (shapeCoordinate c h x y)) ∧
      (∀ K : ℝ → ℝ → ℝ, Measurable (Function.uncurry K) → quad ν K =
        ∫ y, v y * ∫ r, v r * K (shapeCoordinate c h x y) (shapeCoordinate c h x r)) := by
  filter_upwards [stopped_left H σ] with p hp
  intro ν w v
  refine ⟨?_,?_,?_⟩
  · rw [weightedLaw_mass c h k x hh]
    exact (hp w).symm
  · intro g hg
    rw [weightedLaw_lin c h k x hh _ hg,← hp]
    unfold weightedMass
    apply integral_congr_ae
    filter_upwards with y
    unfold v
    ring
  · intro K hK
    rw [weightedLaw_quad c h k x hh _ hK,← hp]
    unfold weightedMass
    apply integral_congr_ae
    filter_upwards with y
    have he : (∫ r, w r * K (shapeCoordinate c h x y) (shapeCoordinate c h x r) ∂(preState X p : Measure ℝ)) =
        ∫ r, v r * K (shapeCoordinate c h x y) (shapeCoordinate c h x r) := by
      rw [← hp]
      unfold weightedMass
      apply integral_congr_ae
      filter_upwards with r
      unfold v
      ring
    rw [he]
    unfold v
    ring


def leftWeighted {Ω : Type*} (u : Paths.Field Ω) (w : ℝ → ℝ) (p : Ω × ℝ) (y : ℝ) :=
  w y * leftField u p y

def leftL {Ω : Type*} (u : Paths.Field Ω) (w : ℝ → ℝ) (c h x : ℝ) (p : Ω × ℝ) :=
  ∫ y, leftWeighted u w p y * originalG (shapeCoordinate c h x y)

def leftQ {Ω : Type*} (u : Paths.Field Ω) (w : ℝ → ℝ) (c h x : ℝ) (p : Ω × ℝ) :=
  ∫ y, leftWeighted u w p y *
    (∫ y',leftWeighted u w p y' * originalK (shapeCoordinate c h x y) (shapeCoordinate c h x y'))

def leftS {Ω : Type*} (u : Paths.Field Ω) (w : ℝ → ℝ) (c h x : ℝ) (p : (Ω × ℝ) × ℝ) :=
  (∫ y, leftWeighted u w p.1 y * originalK (shapeCoordinate c h x y) (shapeCoordinate c h x p.2)) +
  (∫ y, leftWeighted u w p.1 y * originalK (shapeCoordinate c h x p.2) (shapeCoordinate c h x y))

theorem leftWeighted_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry (leftWeighted u w)) :=
  (hw.comp measurable_snd).mul (measurable_leftField hu)

theorem leftL_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) {w : ℝ → ℝ} (hw : Measurable w)
    (c h x : ℝ) : Measurable (leftL u w c h x) := by
  exact ((leftWeighted_meas hu hw).mul ((originalG_meas.comp (coordinate_measurable c h x)).comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable


theorem physicalK_meas (c h x : ℝ) :
    Measurable (Function.uncurry (fun y y' => originalK (shapeCoordinate c h x y) (shapeCoordinate c h x y'))) := by
  change Measurable (Function.uncurry originalK ∘ (fun p : ℝ × ℝ => (shapeCoordinate c h x p.1,shapeCoordinate c h x p.2)))
  have hm := coordinate_measurable c h x
  have h₁ : Measurable (fun p : ℝ × ℝ => shapeCoordinate c h x p.1) := hm.comp measurable_fst
  have h₂ : Measurable (fun p : ℝ × ℝ => shapeCoordinate c h x p.2) := hm.comp measurable_snd
  exact originalK_meas.comp (h₁.prodMk h₂)

theorem leftQ_aux_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) {w : ℝ → ℝ} (hw : Measurable w)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun p : (Ω × ℝ) × ℝ => ∫ r, leftWeighted u w p.1 r * K p.2 r) := by
  have hV : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => leftWeighted u w p.1.1 p.2) := by
    change Measurable (Function.uncurry (leftWeighted u w) ∘
      (fun p : ((Ω × ℝ) × ℝ) × ℝ => (p.1.1,p.2)))
    exact (leftWeighted_meas hu hw).comp (measurable_fst.fst.prodMk measurable_snd)
  have hK' : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => K p.1.2 p.2) := by
    change Measurable (Function.uncurry K ∘ fun p : ((Ω × ℝ) × ℝ) × ℝ => (p.1.2,p.2))
    exact hK.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (hV.mul hK').stronglyMeasurable.integral_prod_right'.measurable

theorem leftQ_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) {w : ℝ → ℝ} (hw : Measurable w)
    (c h x : ℝ) : Measurable (leftQ u w c h x) := by
  let K := fun y y' => originalK (shapeCoordinate c h x y) (shapeCoordinate c h x y')
  have hm := leftQ_aux_meas hu hw (physicalK_meas c h x)
  have hV : Measurable (fun p : (Ω × ℝ) × ℝ => leftWeighted u w p.1 p.2) := leftWeighted_meas hu hw
  have h : Measurable (fun p : (Ω × ℝ) × ℝ => leftWeighted u w p.1 p.2 *
    (∫ r, leftWeighted u w p.1 r * K p.2 r)) := hV.mul hm
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem leftS_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) {w : ℝ → ℝ} (hw : Measurable w)
    (c h x : ℝ) : Measurable (leftS u w c h x) := by
  have hK := physicalK_meas c h x
  have hK' : Measurable (Function.uncurry (fun y y' => originalK (shapeCoordinate c h x y') (shapeCoordinate c h x y))) := by
    change Measurable (Function.uncurry (fun y y' => originalK (shapeCoordinate c h x y) (shapeCoordinate c h x y')) ∘ Prod.swap)
    exact hK.comp measurable_swap
  have h₁ := leftQ_aux_meas hu hw hK'
  have h₂ := leftQ_aux_meas hu hw hK
  exact h₁.add h₂

/-- The measurable derivative formula on positive mass; at zero its value is
irrelevant to any pre-stop integral (the common stop gives positive mass). -/
def Dsharp (x₀ β : ℝ) (B : ℝ[X]) (z : ℝ) :=
  ((2-β)*x₀)/z * Bsharp x₀ β (ShapeTransform.D B) z

theorem Dsharp_meas {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) :
    Measurable (Dsharp x₀ β B) :=
  (measurable_const.div measurable_id).mul (Bsharp_regular hx hβ (ShapeTransform.D B)).2.1

theorem Dsharp_eq_deriv {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    Dsharp x₀ β B z = deriv (Bsharp x₀ β B) z := by
  obtain ⟨hx',hβ'⟩ := admissible_kernel_rectangle hx hβ
  exact (sharp_deriv hx' hβ' (certificateScale_pos hx' hβ') hz B).deriv.symm

def firstAtZero (B D : ℝ → ℝ) (z L Q g S : ℝ) : Fin 4 → ℝ :=
  ![B z+z*D z,D z*L+B z*g,(D z*Q+B z*S)/z-B z*Q/z^2,B z]

theorem firstAtZero_eq {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) {z : ℝ} (hz : 0 < z)
    (L Q g S k : ℝ) (i : Fin 4) :
    firstAtZero (Bsharp x₀ β P) (Dsharp x₀ β P) z L Q g S i =
      deriv (fun t => atomCurve (Bsharp x₀ β P) z L Q g S k t i) 0 := by
  rw [(Bsharp_curve_first hx hβ P (z := z) (r := 0) (L := L) (Q := Q)
    (g := g) (S := S) (k := k) (by simpa using hz) i).deriv]
  fin_cases i <;> simp [firstAtZero,curveFirst,Dsharp_eq_deriv hx hβ P hz]


theorem atomCurve_meas {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → ℝ}
    (hB : Measurable B) (hP : Measurable (fun z => ∫ v in 0..z, B v))
    {z L Q g S k r : Ω → ℝ} (hz : Measurable z) (hL : Measurable L) (hQ : Measurable Q)
    (hg : Measurable g) (hS : Measurable S) (hk : Measurable k) (hr : Measurable r) (i : Fin 4) :
    Measurable (fun p => atomCurve B (z p) (L p) (Q p) (g p) (S p) (k p) (r p) i) := by
  have hm := hz.add hr
  fin_cases i
  · change Measurable (fun p => (z p+r p)*B (z p+r p))
    exact hm.mul (hB.comp hm)
  · change Measurable (fun p => B (z p+r p)*(L p+r p*g p))
    exact (hB.comp hm).mul (hL.add (hr.mul hg))
  · change Measurable (fun p => B (z p+r p)*(Q p+r p*S p+r p^2*k p)/(z p+r p))
    exact ((hB.comp hm).mul ((hQ.add (hr.mul hS)).add ((hr.pow_const 2).mul hk))).div hm
  · change Measurable (fun p => ∫ v in 0..z p+r p, B v)
    exact hP.comp hm

theorem firstAtZero_meas {Ω : Type*} [MeasurableSpace Ω] {B D : ℝ → ℝ}
    (hB : Measurable B) (hD : Measurable D)
    {z L Q g S : Ω → ℝ} (hz : Measurable z) (hL : Measurable L) (hQ : Measurable Q)
    (hg : Measurable g) (hS : Measurable S) (i : Fin 4) :
    Measurable (fun p => firstAtZero B D (z p) (L p) (Q p) (g p) (S p) i) := by
  have hB' := hB.comp hz
  have hD' := hD.comp hz
  fin_cases i
  · change Measurable (fun p => B (z p)+z p*D (z p))
    exact hB'.add (hz.mul hD')
  · change Measurable (fun p => D (z p)*L p+B (z p)*g p)
    exact (hD'.mul hL).add (hB'.mul hg)
  · change Measurable (fun p => (D (z p)*Q p+B (z p)*S p)/z p-B (z p)*Q p/(z p)^2)
    exact (((hD'.mul hQ).add (hB'.mul hS)).div hz).sub ((hB'.mul hQ).div (hz.pow_const 2))
  · exact hB'

def densityRemainder {Ω : Type*} (u : Paths.Field Ω) (x₀ β : ℝ) (B : ℝ[X])
    (c h k x : ℝ) (i : Fin 4) (p : ((Ω × ℝ) × ℝ) × ℝ) :=
  let w := weight h k x
  let z := weightedMass u w p.1.1
  let l := leftL u w c h x p.1.1
  let q := leftQ u w c h x p.1.1
  let g := originalG (shapeCoordinate c h x p.1.2)
  let s := leftS u w c h x p.1
  let r := w p.1.2*p.2
  let f := atomCurve (Bsharp x₀ β B) z l q g s 1
  f r i-f 0 i-r*firstAtZero (Bsharp x₀ β B) (Dsharp x₀ β B) z l q g s i

theorem densityRemainder_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) (c h k x : ℝ) (hh : 0 < h) (i : Fin 4) :
    Measurable (densityRemainder u x₀ β B c h k x i) := by
  have hw := weight_measurable hh k x
  have hz : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => weightedMass u (weight h k x) p.1.1) :=
    (weightedMass_measurable hu hw).comp measurable_fst.fst
  have hL : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => leftL u (weight h k x) c h x p.1.1) :=
    (leftL_meas hu hw c h x).comp measurable_fst.fst
  have hQ : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => leftQ u (weight h k x) c h x p.1.1) :=
    (leftQ_meas hu hw c h x).comp measurable_fst.fst
  have hg : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => originalG (shapeCoordinate c h x p.1.2)) :=
    originalG_meas.comp ((coordinate_measurable c h x).comp measurable_fst.snd)
  have hS : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => leftS u (weight h k x) c h x p.1) :=
    (leftS_meas hu hw c h x).comp measurable_fst
  have hr : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => weight h k x p.1.2*p.2) :=
    (hw.comp measurable_fst.snd).mul measurable_snd
  have hB := (Bsharp_regular hx hβ B).2.1
  have hD := Dsharp_meas hx hβ B
  obtain ⟨_,_,hp,_,_⟩ := Bsharp_primitive_control hx hβ B
  have h₁ := atomCurve_meas hB hp hz hL hQ hg hS (k := fun _ => 1) measurable_const hr i
  have h₂ := atomCurve_meas hB hp hz hL hQ hg hS (k := fun _ => 1) measurable_const (r := fun _ => 0) measurable_const i
  have h₃ := firstAtZero_meas hB hD hz hL hQ hg hS i
  exact (h₁.sub h₂).sub (hr.mul h₃)

def actualRemainder {Ω : Type*} (X : Paths.Process Ω) (x₀ β : ℝ) (B : ℝ[X])
    (c h k x : ℝ) (i : Fin 4) (p : ((Ω × ℝ) × ℝ) × ℝ) :=
  let μ := preState X p.1.1
  let f := fun b => shapeTests (Bsharp x₀ β B) originalG originalK
    (weightedLaw c h k x ((μ : Measure ℝ)+atom b p.1.2)) i
  f p.2-f 0-p.2*derivWithin f (Ici 0) 0

theorem actualRemainder_ae_density {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0)
    (κ : Measure ℝ) [SFinite κ] (hκ : ∀ᵐ b ∂κ, 0 ≤ b)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) (c h k x : ℝ) (hh : 0 < h)
    (hz : ∀ᵐ p ∂stopped P σ, 0 < weightedMass u (weight h k x) p) (i : Fin 4) :
    actualRemainder X x₀ β B c h k x i =ᵐ[((stopped P σ).prod (volume : Measure ℝ)).prod κ]
      densityRemainder u x₀ β B c h k x i := by
  let ν := (stopped P σ).prod (volume : Measure ℝ)
  have hq := Measure.quasiMeasurePreserving_fst (μ := stopped P σ) (ν := (volume : Measure ℝ))
  have hp := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := κ)
  have hb := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := κ)
  filter_upwards [hp.ae (hq.ae (actual_left_pairings H σ c h k x hh)),hp.ae (hq.ae hz),hb.ae hκ] with p hP hZ hmark
  let μ := (preState X p.1.1 : Measure ℝ)
  let law := weightedLaw c h k x μ
  let y := p.1.2
  let w := weight h k x
  let z := weightedMass u w p.1.1
  let g := originalG (shapeCoordinate c h x y)
  let l := leftL u w c h x p.1.1
  let q := leftQ u w c h x p.1.1
  let s := leftS u w c h x p.1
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
    rw [hl,hr]
    rfl
  let f := fun b => shapeTests (Bsharp x₀ β B) originalG originalK
    (weightedLaw c h k x (μ+atom b y)) i
  let curve := atomCurve (Bsharp x₀ β B) z l q g s 1
  have hF (b : ℝ) (hb : 0 ≤ b) : f b = curve (w y*b) i := by
    have hCurve := congrArg (fun a : Fin 4 → ℝ => a i) (original_atomCurve c h k x y hh hb μ (Bsharp x₀ β B) hZ')
    change f b = atomCurve (Bsharp x₀ β B) (mass law) (lin law originalG) (quad law originalK) g
      (lin law (fun t => originalK t (shapeCoordinate c h x y)) + lin law (originalK (shapeCoordinate c h x y))) 1 (w y*b) i at hCurve
    rw [hmass,hL,hQ,hS] at hCurve
    exact hCurve
  have hD := (physical_right_deriv hx hβ B c h k x y hh μ hZ' i (b := 0) le_rfl).derivWithin
    (uniqueDiffWithinAt_Ici 0)
  change derivWithin f (Ici 0) 0 = deriv (fun r => atomCurve (Bsharp x₀ β B) (mass law) (lin law originalG)
    (quad law originalK) g (lin law (fun t => originalK t (shapeCoordinate c h x y)) +
    lin law (originalK (shapeCoordinate c h x y))) 1 r i) (w y*0) * w y at hD
  rw [hmass,hL,hQ,hS,mul_zero] at hD
  have hD' : derivWithin f (Ici 0) 0 =
      firstAtZero (Bsharp x₀ β B) (Dsharp x₀ β B) z l q g s i*w y := by
    rw [firstAtZero_eq hx hβ B hZ l q g s 1 i]
    exact hD
  change f p.2-f 0-p.2*derivWithin f (Ici 0) 0 = _
  rw [hF p.2 hmark,hF 0 le_rfl,hD',mul_zero]
  change curve (w y*p.2) i-curve 0 i-p.2*(firstAtZero (Bsharp x₀ β B) (Dsharp x₀ β B) z l q g s i*w y) =
    curve (w y*p.2) i-curve 0 i-w y*p.2*firstAtZero (Bsharp x₀ β B) (Dsharp x₀ β B) z l q g s i
  ring


/-- Stable generator compensator for each actual original finite-measure
functional is absolutely integrable on the original common stopped clock.
Only the actual solution, original admissible parameters and compact-window
constraints are used. -/
theorem stable_all_four_remainder_integrable {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {ι : Stable.Index} {D : Stable.MarkedPRM ι P F} {γ a h : ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    (S : Stable.Solution D γ μ X u) (ha : 0 < a) (hh : a ≤ h)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X])
    (c k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) (i : Fin 4) :
    let j := ι.val*γ
    let σ := shapeStop X u a j n T t
    let ν := ((stopped P σ).prod volume).prod (Stable.marks ι)
    Integrable (fun p => rate u j p.1 * actualRemainder X x₀ β B c h k x i p) ν := by
  intro j σ ν
  let w := weight h k x
  let ν₀ := (stopped P σ).prod (volume : Measure ℝ)
  let J := actualRemainder X x₀ β B c h k x i
  have ht := ha.trans_le hh
  have hw := weight_nonneg ht k x
  have ⟨hz,hL⟩ := shape_coefficients S.paths ha hh j k x hn T t
  obtain ⟨L,hL⟩ := hL
  have hf := Measure.quasiMeasurePreserving_fst (μ := ν₀) (ν := Stable.marks ι)
  have hg := Measure.quasiMeasurePreserving_snd (μ := ν₀) (ν := Stable.marks ι)
  have hp := Measure.quasiMeasurePreserving_fst (μ := stopped P σ) (ν := (volume : Measure ℝ))
  have hJM : AEStronglyMeasurable J ν := by
    have he := actualRemainder_ae_density S.paths σ (Stable.marks ι)
      ((marks_pos ι).mono fun _ h => h.le) hx₀ hβ B c h k x ht hz i
    exact (densityRemainder_meas S.paths.predictable hx₀ hβ B c h k x ht i).aestronglyMeasurable.congr he.symm
  obtain ⟨M,hM,hR⟩ := physical_relative_remainder hx₀ hβ B
  obtain ⟨d,W,hd,hW,hwin⟩ := stopped_window S.paths ha hh j |x| k hn T t
  have hbound : ∀ᵐ p ∂ν, abs (J p) ≤ 15*M*(W*n)*((L^2+L)*cost p.2) := by
    filter_upwards [hf.ae (hp.ae hwin),hf.ae (hp.ae (stopped_left S.paths σ)),hf.ae hL,
      hg.ae (marks_pos ι)] with p hwinP hlP hLP hb
    let law := (preState X p.1.1 : Measure ℝ)
    let z := mass (weightedLaw c h k x law)
    have hzEq : z = weightedMass u w p.1.1 := by
      change mass (weightedLaw c h k x law) = _
      rw [weightedLaw_mass c h k x ht]
      exact (hlP w).symm
    have hwinZ := (hwinP h ⟨hh,le_rfl⟩ x le_rfl).1
    have hzpos : 0 < z := by rw [hzEq]; exact hd.trans_le hwinZ.1
    have hzmax : z ≤ W*n := by rw [hzEq]; exact hwinZ.2
    have hξ : 0 ≤ fraction u w p.1*p.2 := mul_nonneg hLP.1 hb.le
    have hcost := cost_scale hLP.1 hLP.2 hb.le
    have hrem := (hR c h k x p.1.2 ht law hzpos p.2 hb.le i).2
    change abs (J p) ≤ 15*M*z*min (w p.1.2*p.2/z) ((w p.1.2*p.2/z)^2) at hrem
    have hEq : w p.1.2*p.2/z = fraction u w p.1*p.2 := by
      rw [hzEq]
      unfold fraction
      ring
    rw [hEq,min_comm,← cost] at hrem
    exact hrem.trans (mul_le_mul (mul_le_mul_of_nonneg_left hzmax (by positivity))
      hcost (by unfold cost; positivity) (by positivity))
  have hu := shape_clock S.paths ha j n T t
  have hU := hu.aestronglyMeasurable.comp_quasiMeasurePreserving hf
  have hdom : Integrable (fun p : ((Ω × ℝ) × ℝ) × ℝ =>
      rate u j p.1*(15*M*(W*n)*((L^2+L)*cost p.2))) ν :=
    hu.mul_prod (((cost_integrable ι).const_mul (L^2+L)).const_mul (15*M*(W*n)))
  refine hdom.mono' (hU.mul hJM) ?_
  filter_upwards [hbound, hf.ae (Eventually.of_forall (rate_nonneg u j))] with p hb hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hb hp

#print axioms stable_all_four_remainder_integrable

#print axioms densityRemainder_meas
#print axioms actualRemainder_ae_density

#print axioms leftL_meas
#print axioms leftQ_meas
#print axioms leftS_meas
#print axioms firstAtZero_eq

#print axioms weightedLaw_lin
#print axioms weightedLaw_quad
#print axioms actual_left_pairings
end Unified.DotTakeover.ShapeGenerator
