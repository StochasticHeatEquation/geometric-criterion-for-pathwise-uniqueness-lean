import Unified.DotTakeover.ShapeCutoff
import Unified.DotTakeover.NG.Four
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableCylinder
open Unified.Theory09 Unified.NG ShapeCutoff ShapeStableBand
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

theorem test_bounded {f : ℝ → ℝ} (hf : Test f) : BoundedTest f := by
  obtain ⟨hs,C,hC,h⟩ := hf
  exact ⟨hs,C,hC,fun y => by simpa only [Real.norm_eq_abs] using h y⟩

def rightFirst (V : FiniteMeasure ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y : ℝ) :=
  derivWithin (fun b => V (move ρ y b)) (Ici 0) 0

def physicalRemainder (V : FiniteMeasure ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y r : ℝ) :=
  V (move ρ y r) - V ρ - r * rightFirst V ρ y

theorem rightFirst_eq {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    rightFirst (fun ν => φ (origin ν f)) ρ y =
      fderiv ℝ φ (origin ρ f) (atomVector f y) := by
  let x := origin ρ f
  let v := atomVector f y
  let g := fun s => φ (origin (move ρ y s) f)
  have he (s) (hs : s ∈ Ici (0:ℝ)) : g s = φ (x+s • v) :=
    congrArg φ (origin_move hf ρ y hs)
  exact ((along (hφ.differentiable (by decide)) x v 0).hasDerivWithinAt.congr
    he (he 0 (mem_Ici.mpr le_rfl))).derivWithin (uniqueDiffWithinAt_Ici 0) |>.trans (by simp [x,v])

def physicalMark (V : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (γ : ℝ) (u : Paths.Field Ω) (ω : Ω) (p : Point) :=
  physicalRemainder V (Function.leftLim (fun s => X s ω) p.1) p.2.1
    (markField γ u (fun _ => (1:ℝ)) ω p)

theorem markError_eq_physical {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    markError X γ u f φ = physicalMark (fun ν => φ (origin ν f)) X γ u := by
  funext ω p
  let ρ := Function.leftLim (fun s => X s ω) p.1
  let r := markField γ u (fun _ => (1:ℝ)) ω p
  have hr : 0 ≤ r := by unfold r markField; positivity
  have hm : markVector γ u f (ω,p) = r • atomVector f p.2.1 := by
    funext i
    unfold markVector markField r atomVector
    simp only [Pi.smul_apply,smul_eq_mul,markField,one_mul]
    ring
  unfold markError vectorError physicalMark physicalRemainder
  change φ (origin ρ f + markVector γ u f (ω,p)) - φ (origin ρ f) -
    fderiv ℝ φ (origin ρ f) (markVector γ u f (ω,p)) =
    φ (origin (move ρ p.2.1 r) f) - φ (origin ρ f) -
    r * rightFirst (fun ν => φ (origin ν f)) ρ p.2.1
  rw [hm,origin_move hf ρ _ hr,rightFirst_eq hf hφ,map_smul,smul_eq_mul]

def StableFormula (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (a : Index) (γ : ℝ) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (V H : FiniteMeasure ℝ → ℝ) : Prop :=
  let θ := endTime σ T
  let Y := fun ω => V (X (θ ω) ω)
  let E := fun ω => ∫ s in Ioc (0:ℝ) (θ ω:ℝ), H (preState X (ω,s))
  let J := markBill (fun _ => intensity a) θ (physicalMark V X γ u)
  Integrable Y P ∧ Integrable E P ∧ Integrable J P ∧
    (∫ ω, Y ω ∂P) = V μ + (∫ ω, E ω ∂P) + ∫ ω, J ω ∂P

theorem pathHeat_eq {d : ℕ} {f : Fin d → ℝ → ℝ}
    {φ : Vec d → ℝ} (S : LocalSolution D γ μ X u)
    {θ : Ω → ℝ≥0} (T : ℝ≥0) (hθ : ∀ ω, θ ω ≤ T) :
    (fun ω => ∫ s in (0:ℝ)..T,
      fderiv ℝ φ (pastVector X f ω (s.toNNReal,0,0)) (bandHeat X θ f ω s)) =ᵐ[P]
    fun ω => ∫ s in Ioc (0:ℝ) (θ ω:ℝ),
      fderiv ℝ φ (origin (preState X (ω,s)) f) (heatVector f (preState X (ω,s))) := by
  filter_upwards [S.paths.cadlag] with ω hω
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [Mild.current_eq_left hω] with s hs
  by_cases H : s ∈ Ioc (0:ℝ) (θ ω:ℝ)
  · have hT : s ∈ Ioc (0:ℝ) (T:ℝ) := ⟨H.1,H.2.trans (hθ ω)⟩
    rw [indicator_of_mem H,indicator_of_mem hT]
    have he : bandHeat X θ f ω s = heatVector f (preState X (ω,s)) := by
      funext i
      unfold bandHeat
      rw [indicator_of_mem H.2]
      simp only [heatVector,halfDrift,Gaussian.drift,preState,hs]
    rw [he]
    rfl
  · rw [indicator_of_notMem H]
    by_cases hT : s ∈ Ioc (0:ℝ) (T:ℝ)
    · rw [indicator_of_mem hT]
      have h : ¬ s ≤ (θ ω:ℝ) := fun h => H ⟨hT.1,h⟩
      have he : bandHeat X θ f ω s = 0 := by
        funext i
        unfold bandHeat
        rw [indicator_of_notMem h]
        rfl
      rw [he,map_zero]
    · rw [indicator_of_notMem hT]

theorem cylinder_stable_ito {V H : FiniteMeasure ℝ → ℝ} (hv : Cylinder V H)
    (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A) (n : ℕ) (T t : ℝ≥0)
    {C : ℝ} (hC : 0 ≤ C) (hGrowth : ∀ ν, |V ν| ≤ C*(1+(ν.mass:ℝ))) :
    StableFormula P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T V H := by
  obtain ⟨d,f,φ,hf,hφ,he,hd⟩ := hv
  have hD : (fun ρ => fderiv ℝ φ (origin ρ f) (heatVector f ρ)) = H :=
    funext fun ρ => (directional_eq hφ _ _).symm.trans (hd ρ).deriv
  have hg : ∀ ρ : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ρ (f i))| ≤ C*(1+(ρ.mass:ℝ)) :=
    fun ρ => by change |φ (origin ρ f)| ≤ _; rw [he]; exact hGrowth ρ
  obtain ⟨hi,hj,hk,hm⟩ := stable_shapeStop_growth_nonlinear_mean S (fun i => test_bounded (hf i)) A hA n T t hφ hC hg
  let σ := shapeStop X u A (a.val*γ) n T t
  let θ := endTime σ T
  have hh := pathHeat_eq (f := f) (φ := φ) S (θ := θ) T (endTime_le σ T)
  have hh' : (fun ω => ∫ s in Ioc (0:ℝ) (θ ω:ℝ),
      fderiv ℝ φ (origin (preState X (ω,s)) f) (heatVector f (preState X (ω,s)))) =
      fun ω => ∫ s in Ioc (0:ℝ) (θ ω:ℝ), H (preState X (ω,s)) := by
    funext ω; congr 1; funext s; exact congrFun hD _
  rw [hh'] at hh
  have hV : (fun ν => φ (origin ν f)) = V := funext he
  have hM : markError X γ u f φ = physicalMark V X γ u :=
    (markError_eq_physical hf hφ).trans (congrArg (fun V => physicalMark V X γ u) hV)
  dsimp only at hi hj hk hm
  change Integrable (fun ω => φ (origin (X (θ ω) ω) f)) P at hi
  have hi' := hi.congr (.of_forall fun ω => he (X (θ ω) ω))
  change Integrable (markBill (fun _ => intensity a) θ (markError X γ u f φ)) P at hj
  rw [hM] at hj
  refine ⟨hi',hk.congr hh,hj,?_⟩
  change (∫ ω, V (X (θ ω) ω) ∂P) = V μ + _ + _
  rw [← integral_congr_ae hh,← hM,← he μ]
  refine (integral_congr_ae (.of_forall fun ω => (he (X (θ ω) ω)).symm)).trans hm

#print axioms rightFirst_eq
#print axioms markError_eq_physical
#print axioms pathHeat_eq
#print axioms cylinder_stable_ito
end Unified.DotTakeover.StableCylinder
