import Unified.DotTakeover.StableMeasureFour
import Unified.DotTakeover.ShapeHeat
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableAtomLimit
open Unified.Theory09 Unified.NG StableCylinder StableGrowth StableMeasureFour
open Unified.DotTakeover.ShapeGenerator Unified.DotTakeover.ShapeTransform
open _root_.Theory05.Walsh.Grid
open Polynomial

def physLaw (h k x : ℝ) (ρ : Measure ℝ) : Measure ℝ :=
  ρ.withDensity fun y => ENNReal.ofReal (Theory09.weight h k x y)

theorem physLaw_finite {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (physLaw h k x ρ) := by
  obtain ⟨A,M,hA,hM,hb⟩ := weight_window hh (le_refl h) |x| k
  have hi : Integrable (Theory09.weight h k x) ρ := by
    apply Integrable.of_bound (weight_measurable hh k x).aestronglyMeasurable M
    filter_upwards with y
    rw [Real.norm_of_nonneg (weight_nonneg hh k x y)]
    exact (hb h ⟨le_rfl,le_rfl⟩ x le_rfl y).2
  exact isFiniteMeasure_withDensity_ofReal hi.2

theorem physLaw_lin {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : Measure ℝ) (g : ℝ → ℝ) :
    lin (physLaw h k x ρ) g = ∫ y, Theory09.weight h k x y * g y ∂ρ := by
  unfold lin physLaw
  rw [integral_withDensity_eq_integral_toReal_smul (weight_measurable hh k x).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (weight_nonneg hh k x y),smul_eq_mul]

theorem physLaw_mass {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : Measure ℝ) :
    mass (physLaw h k x ρ) = ∫ y, Theory09.weight h k x y ∂ρ := by
  have he := physLaw_lin hh k x ρ (fun _ => (1:ℝ))
  simpa only [lin,integral_const,smul_eq_mul,mul_one,mass] using he

theorem physLaw_atom {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : Measure ℝ)
    (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    physLaw h k x (ρ + atom b y) = physLaw h k x ρ + atom (Theory09.weight h k x y*b) y := by
  unfold physLaw atom
  rw [withDensity_add_measure,withDensity_smul_measure,densityDirac,← mul_smul,
    ← ENNReal.ofReal_mul hb,mul_comm b]

theorem physLaw_quad {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : FiniteMeasure ℝ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (hKb : ∀ y z, |K y z| ≤ 1) :
    quad (physLaw h k x (ρ:Measure ℝ)) K = squarePair (weightedKernel h k x K) ρ := by
  let w := Theory09.weight h k x
  let ν := physLaw h k x (ρ:Measure ℝ)
  let _ : IsFiniteMeasure ν := physLaw_finite hh k x _
  have hw := (Test.heat hh k x).integrable ρ
  have hm : Measurable (fun s => ∫ t, K s t ∂ν) :=
    hK.stronglyMeasurable.integral_prod_right'.measurable
  change lin (physLaw h k x (ρ:Measure ℝ)) (fun s => ∫ t, K s t ∂ν) =
    ∫ p, weightedKernel h k x K p.1 p.2 ∂(ρ:Measure ℝ).prod (ρ:Measure ℝ)
  rw [physLaw_lin hh k x]
  have hI : Integrable (fun p : ℝ × ℝ => weightedKernel h k x K p.1 p.2)
      ((ρ:Measure ℝ).prod (ρ:Measure ℝ)) := by
    apply (hw.mul_prod hw).mono'
    · exact ((((weight_measurable hh k x).comp measurable_fst).mul
        ((weight_measurable hh k x).comp measurable_snd)).mul hK).aestronglyMeasurable
    · filter_upwards with p
      change ‖weightedKernel h k x K p.1 p.2‖ ≤ w p.1 * w p.2
      rw [weightedKernel,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (weight_nonneg hh k x _),
        abs_of_nonneg (weight_nonneg hh k x _)]
      exact mul_le_of_le_one_right (mul_nonneg (weight_nonneg hh k x _) (weight_nonneg hh k x _)) (hKb _ _)
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with y
  have he := physLaw_lin hh k x (ρ:Measure ℝ) (K y)
  change w y * lin ν (K y) = _
  rw [show lin ν (K y) = _ from he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp [weightedKernel,w,mul_assoc]

theorem readThree_physLaw (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ) (ρ : FiniteMeasure ℝ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (hKb : ∀ y z, |K y z| ≤ 1) :
    readThree (Theory09.weight h k x) (profile c h k x) (weightedKernel h k x K) ρ =
      ![mass (physLaw h k x (ρ:Measure ℝ)),lin (physLaw h k x (ρ:Measure ℝ)) (bellAt c h x),
       quad (physLaw h k x (ρ:Measure ℝ)) K] := by
  funext i
  fin_cases i
  · exact (physLaw_mass hh k x _).symm
  · exact (physLaw_lin hh k x _ _).symm
  · exact (physLaw_quad hh k x ρ hK hKb).symm

theorem value_physLaw {B : ℝ → ℝ} (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ)
    (ρ : FiniteMeasure ℝ) {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hKb : ∀ y z, |K y z| ≤ 1) (hz : 0 < mass (physLaw h k x (ρ:Measure ℝ))) (i : Fin 4) :
    shapeValue B i c h k x K ρ = shapeTests B (bellAt c h x) K (physLaw h k x (ρ:Measure ℝ)) i := by
  unfold shapeValue
  rw [readThree_physLaw c hh k x ρ hK hKb,shapeTests_eq_coordinates _ _ _ _ hz]
  rfl

theorem atom_exact {B : ℝ → ℝ} (c : ℝ) {h : ℝ} (hh : 0 < h) (k x y : ℝ)
    (ρ : FiniteMeasure ℝ) {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hKb : ∀ y z, |K y z| ≤ 1) (hz : 0 < mass (physLaw h k x (ρ:Measure ℝ))) {b : ℝ} (hb : 0 ≤ b) (i : Fin 4) :
    let ν := physLaw h k x (ρ:Measure ℝ)
    shapeValue B i c h k x K (move ρ y b) =
      atomCurve B (mass ν) (lin ν (bellAt c h x)) (quad ν K) (bellAt c h x y)
        (lin ν (fun t => K t y)+lin ν (K y)) (K y y) (Theory09.weight h k x y*b) i := by
  intro ν
  let _ : IsFiniteMeasure ν := physLaw_finite hh k x _
  have he : physLaw h k x (move ρ y b : Measure ℝ) = ν + atom (Theory09.weight h k x y*b) y :=
    physLaw_atom hh k x (ρ:Measure ℝ) y hb
  have hr : 0 ≤ Theory09.weight h k x y*b := mul_nonneg (weight_nonneg hh k x y) hb
  have hz' : 0 < mass (physLaw h k x (move ρ y b : Measure ℝ)) := by
    rw [he,mass_addAtom ν y hr]
    exact add_pos_of_pos_of_nonneg hz hr
  rw [value_physLaw c hh k x _ hK hKb hz' i,he]
  have hg : Integrable (bellAt c h x) ν := Integrable.of_bound
    (Test.bellAt c h x).1.continuous.aestronglyMeasurable 1
      (.of_forall fun t => by rw [Real.norm_eq_abs]; exact bellAt_abs c h x t)
  exact congrArg (fun z : Fin 4 → ℝ => z i)
    (atomCurve_actual ν hz B hg hK (fun y z => by rw [Real.norm_eq_abs]; exact hKb y z) y hr)

theorem atom_rightFirst {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c : ℝ) {h : ℝ} (hh : 0 < h) (k x y : ℝ) (ρ : FiniteMeasure ℝ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (hKb : ∀ y z, |K y z| ≤ 1)
    (hz : 0 < mass (physLaw h k x (ρ:Measure ℝ))) (i : Fin 4) :
    let ν := physLaw h k x (ρ:Measure ℝ)
    let f := fun r => atomCurve (Bsharp x₀ β p) (mass ν) (lin ν (bellAt c h x)) (quad ν K)
      (bellAt c h x y) (lin ν (fun t => K t y)+lin ν (K y)) (K y y) r i
    rightFirst (shapeValue (Bsharp x₀ β p) i c h k x K) ρ y =
      Theory09.weight h k x y * deriv f 0 := by
  intro ν f
  let w := Theory09.weight h k x y
  have hf : DifferentiableAt ℝ f 0 :=
    (Bsharp_curve_first hx₀ hβ p (z := mass ν) (r := 0) (L := lin ν (bellAt c h x)) (Q := quad ν K)
      (g := bellAt c h x y) (S := lin ν (fun t => K t y)+lin ν (K y)) (k := K y y)
      (by simpa using hz) i).differentiableAt
  have hw : HasDerivAt (fun b : ℝ => w*b) w 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul w
  have hf' : HasDerivAt f (deriv f 0) (w*0) := by simpa using hf.hasDerivAt
  have hc := (hf'.comp 0 hw).hasDerivWithinAt (s := Ici 0)
  have he : ∀ b ∈ Ici (0:ℝ), shapeValue (Bsharp x₀ β p) i c h k x K (move ρ y b) = f (w*b) :=
    fun b hb => atom_exact c hh k x y ρ hK hKb hz hb i
  unfold rightFirst
  rw [((hc.congr he (he 0 (mem_Ici.mpr le_rfl))).derivWithin (uniqueDiffWithinAt_Ici 0)),mul_comm]

#print axioms physLaw_quad
#print axioms value_physLaw
#print axioms atom_exact
#print axioms atom_rightFirst
theorem remainder_exact {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c : ℝ) {h : ℝ} (hh : 0 < h) (k x y : ℝ) (ρ : FiniteMeasure ℝ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (hKb : ∀ y z, |K y z| ≤ 1)
    (hz : 0 < mass (physLaw h k x (ρ:Measure ℝ))) (i : Fin 4) {b : ℝ} (hb : 0 ≤ b) :
    let ν := physLaw h k x (ρ:Measure ℝ)
    let f := fun r => atomCurve (Bsharp x₀ β p) (mass ν) (lin ν (bellAt c h x)) (quad ν K)
      (bellAt c h x y) (lin ν (fun t => K t y)+lin ν (K y)) (K y y) r i
    physicalRemainder (shapeValue (Bsharp x₀ β p) i c h k x K) ρ y b =
      f (Theory09.weight h k x y*b) - f 0 - (Theory09.weight h k x y*b)*deriv f 0 := by
  intro ν f
  have h0 : move ρ y 0 = ρ := by
    apply FiniteMeasure.toMeasure_injective
    simp [move]
  have he := atom_exact (B := Bsharp x₀ β p) c hh k x y ρ hK hKb hz hb i
  have hbase := atom_exact (B := Bsharp x₀ β p) c hh k x y ρ hK hKb hz (b := 0) le_rfl i
  rw [h0] at hbase
  unfold physicalRemainder
  rw [he,hbase,atom_rightFirst hx₀ hβ p c hh k x y ρ hK hKb hz i]
  change f (Theory09.weight h k x y*b) - f (Theory09.weight h k x y*0) -
    b*(Theory09.weight h k x y*deriv f 0) = _
  rw [mul_zero]
  ring

theorem remainder_uniform_cost {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    {h : ℝ} (hh : 0 < h) (k x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c y : ℝ) (ρ : FiniteMeasure ℝ)
      (hz : d ≤ mass (physLaw h k x (ρ:Measure ℝ)))
      (K : ℝ → ℝ → ℝ) (hK : Measurable (Function.uncurry K)) (hKb : ∀ y z, |K y z| ≤ 1)
      (i : Fin 4) (b : ℝ) (hb : 0 ≤ b),
      |physicalRemainder (shapeValue (Bsharp x₀ β p) i c h k x K) ρ y b| ≤ C*(Stable.cost b).toReal := by
  obtain ⟨M,hM,hm⟩ := Bsharp_curve_remainder hx₀ hβ p
  obtain ⟨_,W,_,hW,hwb⟩ := weight_window hh (le_refl h) |x| k
  let C := 8*M*W+15*M/d*W^2
  refine ⟨C,by positivity,?_⟩
  intro c y ρ hz K hK hKb i b hb
  let ν := physLaw h k x (ρ:Measure ℝ)
  let z := mass ν
  let w := Theory09.weight h k x y
  have hz' : 0 < z := hd.trans_le hz
  let _ : IsFiniteMeasure ν := physLaw_finite hh k x _
  have hL : |lin ν (bellAt c h x)| ≤ z :=
    lin_unit_bound ν (fun t => by rw [Real.norm_eq_abs]; exact bellAt_abs c h x t)
  have hQ : |quad ν K| ≤ z^2 :=
    quad_unit_bound ν (fun s t => by rw [Real.norm_eq_abs]; exact hKb s t)
  have hS : |lin ν (fun t => K t y)+lin ν (K y)| ≤ 2*z := by
    have h₁ := lin_unit_bound ν (fun t => by rw [Real.norm_eq_abs]; exact hKb t y)
    have h₂ := lin_unit_bound ν (fun t => by rw [Real.norm_eq_abs]; exact hKb y t)
    exact (abs_add_le _ _).trans (by linarith)
  have hw : 0 ≤ w := weight_nonneg hh k x y
  have hwW : w ≤ W := (hwb h ⟨le_rfl,le_rfl⟩ x le_rfl y).2
  obtain ⟨_,hR⟩ := hm hz' (mul_nonneg hw hb) hL hQ (bellAt_abs c h x y) hS (hKb y y) i
  rw [remainder_exact hx₀ hβ p c hh k x y ρ hK hKb hz' i hb]
  refine hR.trans ?_
  by_cases hsmall : b ≤ 1
  · rw [ShapeCutoff.cost_small hb hsmall]
    refine (min_le_right ..).trans ?_
    have h₁ : 15*M/z ≤ 15*M/d := div_le_div_of_nonneg_left (by positivity) hd hz
    have h₂ : (w*b)^2 ≤ W^2*b^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hwW 2) (sq_nonneg _)
    have ht := mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity : 0 ≤ 15*M/d)
    dsimp only [C]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hM) hW.le) (sq_nonneg b)]
  · rw [ShapeCutoff.cost_large (le_of_not_ge hsmall)]
    refine (min_le_left ..).trans ?_
    have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwW hb) (show 0 ≤ 8*M by positivity)
    dsimp only [C]
    nlinarith [mul_nonneg (show 0 ≤ 15*M/d*W^2 by positivity) hb]

theorem lin_unit_limit (ν : Measure ℝ) [IsFiniteMeasure ν] {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hm : ∀ n, Measurable (g n)) (hb : ∀ n x, |g n x| ≤ 1)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => lin ν (g n)) atTop (𝓝 (lin ν f)) := by
  exact tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb n x) (.of_forall ht)

theorem quad_unit_limit (ν : Measure ℝ) [IsFiniteMeasure ν] {K : ℕ → ℝ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} (hm : ∀ n, Measurable (Function.uncurry (K n)))
    (hb : ∀ n y z, |K n y z| ≤ 1) (ht : ∀ y z, Tendsto (fun n => K n y z) atTop (𝓝 (G y z))) :
    Tendsto (fun n => quad ν (K n)) atTop (𝓝 (quad ν G)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => mass ν)
  · exact fun n => ((hm n).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le
      (lin_unit_bound ν (fun z => by rw [Real.norm_eq_abs]; exact hb n y z))
  · exact ae_of_all _ fun y => lin_unit_limit ν
      (fun n => (hm n).comp (measurable_const.prodMk measurable_id)) (fun n z => hb n y z)
      (fun z => ht y z)

set_option maxHeartbeats 1500000 in
theorem remainder_pointwise_limit {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c : ℝ) {h : ℝ} (hh : 0 < h) (k x y : ℝ) (ρ : FiniteMeasure ℝ)
    {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (K n))) (hG : Measurable (Function.uncurry G))
    (hb : ∀ n y z, |K n y z| ≤ 1) (hGb : ∀ y z, |G y z| ≤ 1)
    (ht : ∀ y z, Tendsto (fun n => K n y z) atTop (𝓝 (G y z)))
    (hz : 0 < mass (physLaw h k x (ρ:Measure ℝ))) (i : Fin 4) {b : ℝ} (hb' : 0 ≤ b) :
    Tendsto (fun n => physicalRemainder (shapeValue (Bsharp x₀ β p) i c h k x (K n)) ρ y b)
      atTop (𝓝 (physicalRemainder (shapeValue (Bsharp x₀ β p) i c h k x G) ρ y b)) := by
  let ν := physLaw h k x (ρ:Measure ℝ)
  let _ : IsFiniteMeasure ν := physLaw_finite hh k x _
  let z := mass ν
  let L := lin ν (bellAt c h x)
  let g := bellAt c h x y
  let w := Theory09.weight h k x y
  let Q := fun n => quad ν (K n)
  let S := fun n => lin ν (fun t => K n t y)+lin ν (K n y)
  let U := fun n => K n y y
  let Q' := quad ν G
  let S' := lin ν (fun t => G t y)+lin ν (G y)
  let U' := G y y
  let B := Bsharp x₀ β p
  have hQ : Tendsto Q atTop (𝓝 Q') := quad_unit_limit ν hm hb ht
  have hS : Tendsto S atTop (𝓝 S') :=
    (lin_unit_limit ν (fun n => (hm n).comp (measurable_id.prodMk measurable_const))
      (fun n t => hb n t y) (fun t => ht t y)).add
    (lin_unit_limit ν (fun n => (hm n).comp (measurable_const.prodMk measurable_id))
      (fun n t => hb n y t) (fun t => ht y t))
  have hU : Tendsto U atTop (𝓝 U') := ht y y
  have hf (r : ℝ) : Tendsto (fun n => atomCurve B z L (Q n) g (S n) (U n) r i)
      atTop (𝓝 (atomCurve B z L Q' g S' U' r i)) := by
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · change Tendsto (fun n => B (z+r)*(Q n+r*S n+r^2*U n)/(z+r)) atTop
        (𝓝 (B (z+r)*(Q'+r*S'+r^2*U')/(z+r)))
      exact (((hQ.add (hS.const_mul r)).add (hU.const_mul (r^2))).const_mul _).div_const _
    · exact tendsto_const_nhds
  have hd : Tendsto (fun n => curveFirst B z L (Q n) g (S n) (U n) 0 i)
      atTop (𝓝 (curveFirst B z L Q' g S' U' 0 i)) := by
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · simp only [curveFirst,Matrix.cons_val_two,add_zero,zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0),
        mul_zero]
      exact (((hQ.const_mul (deriv B z)).add (hS.const_mul (B z))).div_const z).sub
        ((hQ.const_mul (B z)).div_const (z^2))
    · exact tendsto_const_nhds
  have hN (n : ℕ) : physicalRemainder (shapeValue B i c h k x (K n)) ρ y b =
      atomCurve B z L (Q n) g (S n) (U n) (w*b) i -
      atomCurve B z L (Q n) g (S n) (U n) 0 i -
      (w*b)*curveFirst B z L (Q n) g (S n) (U n) 0 i := by
    rw [remainder_exact hx₀ hβ p c hh k x y ρ (hm n) (hb n) hz i hb']
    exact congrArg (fun q => atomCurve B z L (Q n) g (S n) (U n) (w*b) i -
      atomCurve B z L (Q n) g (S n) (U n) 0 i - (w*b)*q)
      (Bsharp_curve_first hx₀ hβ p (z := z) (r := 0) (by simpa using hz) i).deriv
  have hN' : physicalRemainder (shapeValue B i c h k x G) ρ y b =
      atomCurve B z L Q' g S' U' (w*b) i -
      atomCurve B z L Q' g S' U' 0 i - (w*b)*curveFirst B z L Q' g S' U' 0 i := by
    rw [remainder_exact hx₀ hβ p c hh k x y ρ hG hGb hz i hb']
    exact congrArg (fun q => atomCurve B z L Q' g S' U' (w*b) i -
      atomCurve B z L Q' g S' U' 0 i - (w*b)*q)
      (Bsharp_curve_first hx₀ hβ p (z := z) (r := 0) (by simpa using hz) i).deriv
  rw [hN']
  exact (((hf (w*b)).sub (hf 0)).sub (hd.const_mul _)).congr (fun n => (hN n).symm)

#print axioms remainder_exact
#print axioms remainder_uniform_cost
#print axioms quad_unit_limit
#print axioms remainder_pointwise_limit
end Unified.DotTakeover.StableAtomLimit
