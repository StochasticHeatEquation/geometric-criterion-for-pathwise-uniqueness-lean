import Unified.DotTakeover.StoppedShapeUnified
import Unified.Theory08.StateNoise

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.DotTakeover.CertificateNoise14
open Unified.Theory09 Unified.NGL Unified.NG Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform StableCylinder
open Unified.Theory08

def temporalV (x₀ β c h k x : ℝ) (s j w b₀ : Polynomial ℝ) (ρ : FiniteMeasure ℝ) :=
  value (Bsharp x₀ β s) 0 c h k x ρ +
  value (Bsharp x₀ β j) 2 c h k x ρ +
  value (Bsharp x₀ β w) 1 c h k x ρ -
  value (Bsharp x₀ β b₀) 3 c h k x ρ

def atomV (V : FiniteMeasure ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y : ℝ) (b : ℝ) :=
  V (move ρ y b)

theorem atom_first {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c h k x y : ℝ) (hh : 0 < h) (ρ : FiniteMeasure ℝ)
    (hz : 0 < mass (weightedLaw c h k x (ρ : Measure ℝ))) (i : Fin 4)
    {b : ℝ} (hb : 0 ≤ b) :
    DifferentiableWithinAt ℝ (atomV (value (Bsharp x₀ β p) i c h k x) ρ y) (Ici 0) b :=
  (physical_right_deriv hx hβ p c h k x y hh (ρ:Measure ℝ) hz i hb).differentiableWithinAt

theorem atom_second {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c h k x y : ℝ) (hh : 0 < h) (ρ : FiniteMeasure ℝ)
    (hz : 0 < mass (weightedLaw c h k x (ρ : Measure ℝ))) (i : Fin 4) :
    DifferentiableWithinAt ℝ (rightD (atomV (value (Bsharp x₀ β p) i c h k x) ρ y)) (Ici 0) 0 :=
  (physical_right_second hx hβ p c h k x y hh (ρ:Measure ℝ) hz i).differentiableWithinAt

theorem rightD_four {f g p q : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : DifferentiableWithinAt ℝ f (Ici 0) b)
    (hg : DifferentiableWithinAt ℝ g (Ici 0) b)
    (hp : DifferentiableWithinAt ℝ p (Ici 0) b)
    (hq : DifferentiableWithinAt ℝ q (Ici 0) b) :
    rightD (fun r => f r + g r + p r - q r) b =
      rightD f b + rightD g b + rightD p b - rightD q b :=
  (((hf.hasDerivWithinAt.add hg.hasDerivWithinAt).add hp.hasDerivWithinAt).sub
      hq.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 b hb)

theorem rightD_first_temporal {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ)
    (c h k x y : ℝ) (hh : 0 < h) (ρ : FiniteMeasure ℝ)
    (hz : 0 < mass (weightedLaw c h k x (ρ : Measure ℝ))) {b : ℝ} (hb : 0 ≤ b) :
    rightD (atomV (temporalV x₀ β c h k x s j w b₀) ρ y) b =
      rightD (atomV (value (Bsharp x₀ β s) 0 c h k x) ρ y) b +
      rightD (atomV (value (Bsharp x₀ β j) 2 c h k x) ρ y) b +
      rightD (atomV (value (Bsharp x₀ β w) 1 c h k x) ρ y) b -
      rightD (atomV (value (Bsharp x₀ β b₀) 3 c h k x) ρ y) b :=
  rightD_four hb (atom_first hx hβ s c h k x y hh ρ hz 0 hb)
    (atom_first hx hβ j c h k x y hh ρ hz 2 hb)
    (atom_first hx hβ w c h k x y hh ρ hz 1 hb)
    (atom_first hx hβ b₀ c h k x y hh ρ hz 3 hb)

theorem remainder_temporal {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ)
    (c h k x y : ℝ) (hh : 0 < h) (ρ : FiniteMeasure ℝ)
    (hz : 0 < mass (weightedLaw c h k x (ρ : Measure ℝ))) (r : ℝ) :
    physicalRemainder (temporalV x₀ β c h k x s j w b₀) ρ y r =
      physicalRemainder (value (Bsharp x₀ β s) 0 c h k x) ρ y r +
      physicalRemainder (value (Bsharp x₀ β j) 2 c h k x) ρ y r +
      physicalRemainder (value (Bsharp x₀ β w) 1 c h k x) ρ y r -
      physicalRemainder (value (Bsharp x₀ β b₀) 3 c h k x) ρ y r := by
  have e := rightD_first_temporal hx hβ s j w b₀ c h k x y hh ρ hz (b := 0) le_rfl
  change rightFirst (temporalV x₀ β c h k x s j w b₀) ρ y =
    rightFirst (value (Bsharp x₀ β s) 0 c h k x) ρ y +
    rightFirst (value (Bsharp x₀ β j) 2 c h k x) ρ y +
    rightFirst (value (Bsharp x₀ β w) 1 c h k x) ρ y -
    rightFirst (value (Bsharp x₀ β b₀) 3 c h k x) ρ y at e
  unfold physicalRemainder
  rw [e]
  unfold temporalV
  ring

theorem second_temporal {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ)
    (c h k x y : ℝ) (hh : 0 < h) (ρ : FiniteMeasure ℝ)
    (hz : 0 < mass (weightedLaw c h k x (ρ : Measure ℝ))) :
    NG.rightSecond (temporalV x₀ β c h k x s j w b₀) ρ y =
      NG.rightSecond (value (Bsharp x₀ β s) 0 c h k x) ρ y +
      NG.rightSecond (value (Bsharp x₀ β j) 2 c h k x) ρ y +
      NG.rightSecond (value (Bsharp x₀ β w) 1 c h k x) ρ y -
      NG.rightSecond (value (Bsharp x₀ β b₀) 3 c h k x) ρ y := by
  let fs := rightD (atomV (value (Bsharp x₀ β s) 0 c h k x) ρ y)
  let fj := rightD (atomV (value (Bsharp x₀ β j) 2 c h k x) ρ y)
  let fw := rightD (atomV (value (Bsharp x₀ β w) 1 c h k x) ρ y)
  let fb := rightD (atomV (value (Bsharp x₀ β b₀) 3 c h k x) ρ y)
  have e : EqOn (rightD (atomV (temporalV x₀ β c h k x s j w b₀) ρ y))
      (fun r => fs r + fj r + fw r - fb r) (Ici 0) := by
    intro b hb
    exact rightD_first_temporal hx hβ s j w b₀ c h k x y hh ρ hz hb
  have hc := rightD_congr e (x := 0) (mem_Ici.mpr le_rfl)
  change rightD (rightD (atomV (temporalV x₀ β c h k x s j w b₀) ρ y)) 0 =
    rightD fs 0 + rightD fj 0 + rightD fw 0 - rightD fb 0
  calc
    _ = rightD (fun r => fs r + fj r + fw r - fb r) 0 := hc
    _ = _ := rightD_four le_rfl (atom_second hx hβ s c h k x y hh ρ hz 0)
      (atom_second hx hβ j c h k x y hh ρ hz 2)
      (atom_second hx hβ w c h k x y hh ρ hz 1)
      (atom_second hx hβ b₀ c h k x y hh ρ hz 3)

/-- The signed compensated integral is the same mark integral, without a
separate assumption on the negative part. -/
theorem levy_eq_mark (a : Unified.Stable.Index) (f : ℝ → ℝ) :
    levy a f = ∫ b, compError f b ∂Unified.Stable.marks a := by
  unfold levy Unified.Stable.marks
  rw [integral_withDensity_eq_integral_toReal_smul
    (Unified.Stable.measurable_density a).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro b hb
  change compError f b * Unified.Stable.density a b = (ENNReal.ofReal (Unified.Stable.density a b)).toReal • compError f b
  rw [ENNReal.toReal_ofReal (Unified.Stable.density_pos a hb).le, smul_eq_mul]
  ring

theorem compError_atom (V : FiniteMeasure ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y r : ℝ) :
    compError (atomV V ρ y) r = physicalRemainder V ρ y r := by
  have h0 : move ρ y 0 = ρ := by
    apply FiniteMeasure.toMeasure_injective
    simp [move]
  unfold compError atomV physicalRemainder rightFirst rightD
  rw [h0]

theorem inserted_atom {F : Unified.Theory08.Test} {a T : ℝ → ℝ}
    {V : FiniteMeasure ℝ → ℝ}
    (hVal : ∀ ρ : FiniteMeasure ℝ, F (∫ r, a r ∂(ρ : Measure ℝ))
      (Unified.Theory08.normalized a T (ρ : Measure ℝ)) = V ρ)
    (ρ : FiniteMeasure ℝ) (y : ℝ) :
    inserted F a T (ρ : Measure ℝ) y = atomV V ρ y := by
  funext b
  exact hVal (move ρ y b)

theorem inserted_levy {F : Unified.Theory08.Test} {a T : ℝ → ℝ}
    {V : FiniteMeasure ℝ → ℝ}
    (hVal : ∀ ρ : FiniteMeasure ℝ, F (∫ r, a r ∂(ρ : Measure ℝ))
      (Unified.Theory08.normalized a T (ρ : Measure ℝ)) = V ρ)
    (ρ : FiniteMeasure ℝ) (y : ℝ) (i : Unified.Stable.Index) :
    levy i (inserted F a T (ρ : Measure ℝ) y) =
      ∫ b, physicalRemainder V ρ y b ∂Unified.Stable.marks i := by
  rw [inserted_atom hVal,levy_eq_mark]
  exact integral_congr_ae (ae_of_all _ (compError_atom V ρ y))

theorem inserted_second {F : Unified.Theory08.Test} {a T : ℝ → ℝ}
    {V : FiniteMeasure ℝ → ℝ}
    (hVal : ∀ ρ : FiniteMeasure ℝ, F (∫ r, a r ∂(ρ : Measure ℝ))
      (Unified.Theory08.normalized a T (ρ : Measure ℝ)) = V ρ)
    (ρ : FiniteMeasure ℝ) (y : ℝ) :
    rightD (rightD (inserted F a T (ρ : Measure ℝ) y)) 0 = NG.rightSecond V ρ y := by
  rw [inserted_atom hVal]
  rfl

theorem integral_four {E : Type*} [MeasurableSpace E] {m : Measure E}
    {f g p q : E → ℝ} (hf : Integrable f m) (hg : Integrable g m)
    (hp : Integrable p m) (hq : Integrable q m) :
    (∫ x, f x + g x + p x - q x ∂m) =
      (∫ x, f x ∂m) + (∫ x, g x ∂m) + (∫ x, p x ∂m) - (∫ x, q x ∂m) := by
  calc
    _ = (∫ x, ((f+g)+p) x ∂m) - (∫ x, q x ∂m) :=
      integral_sub ((hf.add hg).add hp) hq
    _ = ((∫ x, (f+g) x ∂m) + (∫ x, p x ∂m)) - (∫ x, q x ∂m) :=
      congrArg (fun v : ℝ => v - (∫ x, q x ∂m)) (integral_add (hf.add hg) hp)
    _ = _ := congrArg (fun v : ℝ => v + (∫ x, p x ∂m) - (∫ x, q x ∂m)) (integral_add hf hg)

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {FF : Filtration ℝ≥0 m}
  [FF.IsRightContinuous] [FF.IsComplete P] {γ : ℝ} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem stopped_mass_pos {α A h : ℝ} (H : Paths.PathData P FF α μ X u)
    (hA : 0 < A) (hh : A ≤ h) (q c k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) :
    ∀ᵐ v ∂stopped P (shapeStop X u A q n T t),
      0 < mass (weightedLaw c h k x (preState X v : Measure ℝ)) := by
  filter_upwards [(shape_coefficients H hA hh q k x hn T t).1,
    actual_left_pairings H (shapeStop X u A q n T t) c h k x (hA.trans_le hh)]
    with v hv hp
  rw [hp.1]
  exact hv

/-- Actual weighted stable compensator of the signed four tests. No signed
Bochner linearity is used without deriving integrability from stable_physical. -/
theorem stable_temporal {a : Unified.Stable.Index} {D : Unified.Stable.MarkedPRM a P FF}
    (S : Unified.Stable.LocalSolution D γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ) :
    let ν := stopped P (shapeStop X u A (a.val*γ) n T t)
    let V := temporalV x₀ β c h k x s j w b₀
    let J := fun v : ((Ω × ℝ) × ℝ) × ℝ =>
      rate u (a.val*γ) v.1 * physicalRemainder V (preState X v.1.1) v.1.2 v.2
    let R := fun v : Ω × ℝ => ∫ y, ∫ b, J ((v,y),b) ∂Unified.Stable.marks a
    Integrable J ((ν.prod volume).prod (Unified.Stable.marks a)) ∧
    Integrable R ν ∧
    R =ᵐ[ν] (fun v => StableFinal.jumpRate a X u γ x₀ β s 0 c h k x v +
      StableFinal.jumpRate a X u γ x₀ β j 2 c h k x v +
      StableFinal.jumpRate a X u γ x₀ β w 1 c h k x v -
      StableFinal.jumpRate a X u γ x₀ β b₀ 3 c h k x v) := by
  intro ν V J R
  let Js := StableFinal.jumpIntegrand a X u γ x₀ β s 0 c h k x
  let Jj := StableFinal.jumpIntegrand a X u γ x₀ β j 2 c h k x
  let Jw := StableFinal.jumpIntegrand a X u γ x₀ β w 1 c h k x
  let Jb := StableFinal.jumpIntegrand a X u γ x₀ β b₀ 3 c h k x
  have hs : Integrable Js ((ν.prod volume).prod (Unified.Stable.marks a)) :=
    (StableFinal.stable_physical S A hA hn T t hh hc k x hx hβ s 0).2.2.1
  have hj : Integrable Jj ((ν.prod volume).prod (Unified.Stable.marks a)) :=
    (StableFinal.stable_physical S A hA hn T t hh hc k x hx hβ j 2).2.2.1
  have hw : Integrable Jw ((ν.prod volume).prod (Unified.Stable.marks a)) :=
    (StableFinal.stable_physical S A hA hn T t hh hc k x hx hβ w 1).2.2.1
  have hb : Integrable Jb ((ν.prod volume).prod (Unified.Stable.marks a)) :=
    (StableFinal.stable_physical S A hA hn T t hh hc k x hx hβ b₀ 3).2.2.1
  have hz := stopped_mass_pos S.paths hA hh (a.val*γ) c k x hn T t
  have he : J =ᵐ[(ν.prod volume).prod (Unified.Stable.marks a)]
      (fun v => Js v + Jj v + Jw v - Jb v) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae hz)] with v hv
    change rate u (a.val*γ) v.1 * physicalRemainder V (preState X v.1.1) v.1.2 v.2 = _
    rw [remainder_temporal hx hβ s j w b₀ c h k x v.1.2 (hA.trans_le hh) _ hv]
    simp only [Js,Jj,Jw,Jb,StableFinal.jumpIntegrand,← StableFinal.remainder_eq]
    ring
  have hi := (((hs.add hj).add hw).sub hb).congr he.symm
  refine ⟨hi,hi.integral_prod_left.integral_prod_left,?_⟩
  have he' : ∀ᵐ v ∂ν.prod volume, (∫ b, J (v,b) ∂Unified.Stable.marks a) =
      (∫ b, Js (v,b) ∂Unified.Stable.marks a) +
      (∫ b, Jj (v,b) ∂Unified.Stable.marks a) +
      (∫ b, Jw (v,b) ∂Unified.Stable.marks a) -
      (∫ b, Jb (v,b) ∂Unified.Stable.marks a) := by
    filter_upwards [Measure.ae_ae_of_ae_prod he,hs.prod_right_ae,hj.prod_right_ae,
      hw.prod_right_ae,hb.prod_right_ae] with v hv hs' hj' hw' hb'
    rw [integral_congr_ae hv]
    exact integral_four hs' hj' hw' hb'
  filter_upwards [Measure.ae_ae_of_ae_prod he',hs.integral_prod_left.prod_right_ae,
    hj.integral_prod_left.prod_right_ae,hw.integral_prod_left.prod_right_ae,
    hb.integral_prod_left.prod_right_ae] with v hv hs' hj' hw' hb'
  unfold R StableFinal.jumpRate
  rw [integral_congr_ae hv]
  exact integral_four hs' hj' hw' hb'

/-- Actual weighted Gaussian quadratic correction of the identical four tests. -/
theorem gaussian_temporal {W : WhiteNoise P FF}
    (S : Gaussian.Solution W γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (s j w b₀ : Polynomial ℝ) :
    let ν := stopped P (shapeStop X u A (2*γ) n T t)
    let V := temporalV x₀ β c h k x s j w b₀
    let J := fun v : (Ω × ℝ) × ℝ =>
      rate u (2*γ) v * NG.rightSecond V (preState X v.1) v.2
    let R := fun v : Ω × ℝ => ∫ y, J (v,y)
    Integrable J (ν.prod volume) ∧ Integrable R ν ∧
    R =ᵐ[ν] (fun v =>
      (∫ y, NGL.covariance X u γ x₀ β s 0 c h k x (v,y)) +
      (∫ y, NGL.covariance X u γ x₀ β j 2 c h k x (v,y)) +
      (∫ y, NGL.covariance X u γ x₀ β w 1 c h k x (v,y)) -
      (∫ y, NGL.covariance X u γ x₀ β b₀ 3 c h k x (v,y))) := by
  intro ν V J R
  let Js := NGL.covariance X u γ x₀ β s 0 c h k x
  let Jj := NGL.covariance X u γ x₀ β j 2 c h k x
  let Jw := NGL.covariance X u γ x₀ β w 1 c h k x
  let Jb := NGL.covariance X u γ x₀ β b₀ 3 c h k x
  have hs : Integrable Js (ν.prod volume) := (gaussian_physical S hA hn T t hh hc k x hx hβ s 0).2.2.1
  have hj : Integrable Jj (ν.prod volume) := (gaussian_physical S hA hn T t hh hc k x hx hβ j 2).2.2.1
  have hw : Integrable Jw (ν.prod volume) := (gaussian_physical S hA hn T t hh hc k x hx hβ w 1).2.2.1
  have hb : Integrable Jb (ν.prod volume) := (gaussian_physical S hA hn T t hh hc k x hx hβ b₀ 3).2.2.1
  have hz := stopped_mass_pos S.paths hA hh (2*γ) c k x hn T t
  have he : J =ᵐ[ν.prod volume] (fun v => Js v + Jj v + Jw v - Jb v) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with v hv
    change rate u (2*γ) v * NG.rightSecond V (preState X v.1) v.2 = _
    rw [second_temporal hx hβ s j w b₀ c h k x v.2 (hA.trans_le hh) _ hv]
    simp only [Js,Jj,Jw,Jb,NGL.covariance,← second_eq]
    ring
  have hi := (((hs.add hj).add hw).sub hb).congr he.symm
  refine ⟨hi,hi.integral_prod_left,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod he,hs.prod_right_ae,hj.prod_right_ae,
    hw.prod_right_ae,hb.prod_right_ae] with v hv hs' hj' hw' hb'
  unfold R
  rw [integral_congr_ae hv]
  exact integral_four hs' hj' hw' hb'

#print axioms levy_eq_mark
#print axioms inserted_levy
#print axioms inserted_second
#print axioms stable_temporal
#print axioms gaussian_temporal
#print axioms remainder_temporal
#print axioms second_temporal
end Unified.DotTakeover.CertificateNoise14
