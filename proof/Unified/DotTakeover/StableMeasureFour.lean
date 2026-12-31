import Unified.DotTakeover.StableFour
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableMeasureFour
open Unified.Theory09 Unified.NG StableCylinder
open Unified.DotTakeover.ShapeTransform
open _root_.Theory05.Walsh.Grid
open Polynomial

theorem move_max (ρ : FiniteMeasure ℝ) (y b : ℝ) : move ρ y b = move ρ y (max b 0) := by
  apply FiniteMeasure.toMeasure_injective
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb]
  · simp [move,max_eq_right (le_of_not_ge hb),ENNReal.ofReal_of_nonpos (le_of_not_ge hb)]

theorem origin_move_all {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i))
    (ρ : FiniteMeasure ℝ) (y b : ℝ) :
    origin (move ρ y b) f = origin ρ f + max b 0 • atomVector f y := by
  rw [move_max,origin_move hf ρ y (le_max_right _ _)]

theorem origin_move_cont {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i))
    (ρ : FiniteMeasure ℝ) (y : ℝ) : Continuous (fun b => origin (move ρ y b) f) := by
  simp_rw [origin_move_all hf]
  fun_prop

theorem readThree_move_cont {w v : ℝ → ℝ} (hw : Test w) (hv : Test v)
    {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    Continuous (fun b => readThree w v K (move ρ y b)) := by
  obtain ⟨d,f,φ,hf,hφ,he,hd⟩ := tensor_cylinder hk
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun b => Gaussian.pair (move ρ y b) w)
    exact (continuous_apply (0:Fin 1)).comp (origin_move_cont (f := fun _ => w) (fun _ => hw) ρ y)
  · change Continuous (fun b => Gaussian.pair (move ρ y b) v)
    exact (continuous_apply (0:Fin 1)).comp (origin_move_cont (f := fun _ => v) (fun _ => hv) ρ y)
  · change Continuous (fun b => squarePair K (move ρ y b))
    simp_rw [← he]
    exact hφ.continuous.comp (origin_move_cont hf ρ y)

theorem primitive_Bsharp_meas {x β : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (p : Polynomial ℝ) :
    Measurable (fun z => ∫ w in 0..z, Bsharp x β p w) := by
  obtain ⟨hc,hm,hi,_⟩ := Bsharp_regular hx hβ p
  apply measurable_of_restrict_of_restrict_compl (s := Ioi 0) measurableSet_Ioi
  · exact (continuousOn_iff_continuous_domRestrict.mp (primitive_smooth hc hm hi).continuousOn).measurable
  · have he : ((Ioi (0:ℝ))ᶜ).domRestrict (fun z => ∫ w in 0..z, Bsharp x β p w) = fun _ => 0 := by
      funext z
      have hz : (z:ℝ) ≤ 0 := le_of_not_gt z.property
      change (∫ w in 0..(z:ℝ), Bsharp x β p w) = 0
      rw [intervalIntegral.integral_of_ge hz,neg_eq_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro w hw
      simp [Bsharp,sharp,not_lt_of_ge hw.2]
    rw [he]
    exact measurable_const

theorem four_Bsharp_meas {x β : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x)/(1-x))) (p : Polynomial ℝ) (i : Fin 4) :
    Measurable (four (Bsharp x β p) i) := by
  obtain ⟨hc,hm,hi,_⟩ := Bsharp_regular hx hβ p
  have hz : Measurable (fun v : Vec 3 => v 0) := measurable_pi_apply _
  have hmz := hm.comp hz
  fin_cases i
  · exact hz.mul hmz
  · exact hmz.mul (measurable_pi_apply _)
  · exact (hmz.mul (measurable_pi_apply _)).div hz
  · exact (primitive_Bsharp_meas hx hβ p).comp hz

theorem physicalRemainder_Bsharp_meas {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ)
    {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    Measurable (physicalRemainder (shapeValue (Bsharp x₀ β p) i c h k x K) ρ y) := by
  have hw := Test.heat hh k x
  have hv := hw.mul (Test.bellAt c h x)
  have hcont := readThree_move_cont hw hv (weighted_smooth hk h k x) ρ y
  have hm := (four_Bsharp_meas hx hβ p i).comp hcont.measurable
  exact (hm.sub measurable_const).sub (measurable_id.mul measurable_const)

#print axioms readThree_move_cont
#print axioms primitive_Bsharp_meas
#print axioms physicalRemainder_Bsharp_meas
end Unified.DotTakeover.StableMeasureFour
