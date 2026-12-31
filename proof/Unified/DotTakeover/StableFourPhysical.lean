import Unified.DotTakeover.StableRate
import Unified.DotTakeover.StableMeasureFour
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableFourPhysical
open Unified.Theory09 Unified.NG StableCylinder StableGrowth StableFloor StableFour StableRate StableMeasureFour
open Unified.DotTakeover.ShapeTransform Unified.Stable.Laplace
open _root_.Theory05.Walsh.Grid
open Polynomial

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

theorem stable_four_path_mark_integrable (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {B : ℝ → ℝ} (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ z, 0 < z → |B z| ≤ M)
    {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    let V := shapeValue B i c h k x K
    let σ := shapeStop X u A (a.val*γ) n T t
    ∀ᵐ ω ∂P, IntegrableOn (physicalMark V X γ u ω) (before (endTime σ T ω)) (intensity a) := by
  intro V σ
  let w := Theory09.weight h k x
  let v := profile c h k x
  let U := weightedKernel h k x K
  let φ := four B i
  let R := readThree w v U
  have hw : Test w := Test.heat (hA.trans_le hh) _ _
  have hv : Test v := hw.mul (Test.bellAt c h x)
  have hU : SmoothSum U := weighted_smooth hk h k x
  obtain ⟨d,hd,hl⟩ := weight_floor hA hh x k hn
  let ψ := extension d φ
  have hψ : ContDiff ℝ 2 ψ := extension_smooth (four_smooth hB hm hi i) hd
  obtain ⟨C,hC,hg⟩ := extension_four_growth hM hBound c (hA.trans_le hh) k x hk hd i
  have hF := cylinder_mark_path_integrable (three_cylinder hw hv hU hψ) S A hA n T t hC hg
  have hc (ρ : FiniteMeasure ℝ) (hρ : 1/(n:ℝ) ≤ anchor A ρ) :
      ψ =ᶠ[𝓝 (R ρ)] φ := extension_local hd (hl ρ hρ)
  let θ := endTime σ T
  have hσT (ω) : σ ω ≤ T := ((min_le_right ..).trans (min_le_left ..)).trans
    (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hstop (ω) : (θ ω : WithTop ℝ≥0) ≤ σ ω := (endTime_eq hσT ω).le
  have hfloor (ω) : (θ ω : WithTop ℝ≥0) ≤ floorStop (fun s => X s ω) A n :=
    (hstop ω).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  filter_upwards [hF,S.paths.cadlag] with ω hI hω
  apply hI.congr
  filter_upwards [ae_restrict_mem (before_meas _),ae_restrict_of_ae (no_fixed_time a 0)] with p hp hp0
  have hp0' : 0 < p.1 := lt_of_le_of_ne bot_le hp0.symm
  have hst : p.1 ≤ θ ω := hp
  have hpre := anchor_left hω hA hp0' ((WithTop.coe_le_coe.mpr hst).trans (hfloor ω))
  let ρ := Function.leftLim (fun s => X s ω) p.1
  let r := markField γ u (fun _ => (1:ℝ)) ω p
  have hr : 0 ≤ r := by unfold r markField; positivity
  change physicalRemainder (fun ν => ψ (R ν)) ρ p.2.1 r = physicalRemainder V ρ p.2.1 r
  apply remainder_congr hr
  · intro q hq
    change (extension d φ) (R (move ρ p.2.1 q)) = φ (R (move ρ p.2.1 q))
    refine (extension_local hd (x := R (move ρ p.2.1 q)) ?_).eq_of_nhds
    change d ≤ Gaussian.pair (move ρ p.2.1 q) w
    have he : Gaussian.pair (move ρ p.2.1 q) w = Gaussian.pair ρ w + q*w p.2.1 :=
      congrFun (origin_move (f := fun _ : Fin 1 => w) (fun _ => hw) ρ p.2.1 hq) 0
    rw [he]
    exact (hl ρ hpre).trans (le_add_of_nonneg_right (mul_nonneg hq (weight_nonneg (hA.trans_le hh) _ _ _)))
  · exact (hc ρ hpre).eq_of_nhds

def PhysicalFormula (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (a : Index) (γ : ℝ) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (V H : FiniteMeasure ℝ → ℝ) : Prop :=
  let θ := endTime σ T
  let Y := fun ω => V (X (θ ω) ω)
  let E := fun ω => ∫ s in Ioc (0:ℝ) (θ ω:ℝ), H (preState X (ω,s))
  let J := fun ω => ∫ s in Ioc (0:ℝ) (θ ω:ℝ), spatialGenerator a V X γ u ω s
  Integrable Y P ∧ Integrable E P ∧ Integrable J P ∧
    (∫ ω, Y ω ∂P) = V μ + (∫ ω, E ω ∂P) + ∫ ω, J ω ∂P

theorem physical_formula {V H : FiniteMeasure ℝ → ℝ} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (h : StableFormula P μ X u a γ σ T V H)
    (hm : ∀ ρ y, Measurable (physicalRemainder V ρ y))
    (hi : ∀ᵐ ω ∂P, IntegrableOn (physicalMark V X γ u ω) (before (endTime σ T ω)) (intensity a)) :
    PhysicalFormula P μ X u a γ σ T V H := by
  obtain ⟨hY,hE,hJ,hEq⟩ := h
  have he : (markBill (fun _ => intensity a) (endTime σ T) (physicalMark V X γ u)) =ᵐ[P]
      fun ω => ∫ s in Ioc (0:ℝ) (endTime σ T ω:ℝ), spatialGenerator a V X γ u ω s := by
    filter_upwards [hi] with ω hw
    exact (spatialGenerator_markBill hm ω _ hw).2.symm
  exact ⟨hY,hE,hJ.congr he,hEq.trans (by rw [integral_congr_ae he])⟩

theorem certificate_stable_physical_four (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    let B := Bsharp x₀ β p
    let V := shapeValue B i c h k x K
    PhysicalFormula P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T V
      (shapeHeat B i c h k x K) := by
  obtain ⟨hc,hm,hi,M,hM,hB⟩ := Bsharp_regular hx₀ hβ p
  apply physical_formula (certificate_stable_four S A hA hn T t hh c k x hx₀ hβ p hk i)
  · exact physicalRemainder_Bsharp_meas hx₀ hβ p c (hA.trans_le hh) k x hk i
  · exact stable_four_path_mark_integrable S A hA hn T t hh c k x hc hm hi hM
      (fun z hz => (hB z hz).1) hk i

open scoped ContDiff in
theorem certificate_stable_physical_family (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) {G : NTA.Field2} (hg : ContDiff ℝ ∞ G)
    (hu : ∀ z, |G z| ≤ 1) (hb : NTA.BoundedDerivatives G) :
    let B := Bsharp x₀ β p
    ∃ K : ℕ → NTA.Kernel, NTA.Approximation (NTA.heat h x) G K ∧
      (let U := fun j => weightedKernel h k x (K j)
       let V := weightedKernel h k x (fun y z => G (y,z))
       TendstoUniformly (fun j (p : NTA.Plane) => slot (U j) p.1 p.2)
         (fun p => slot V p.1 p.2) atTop ∧
       TendstoUniformly (fun j (p : NTA.Plane) => slot (fun y z => U j z y) p.1 p.2)
         (fun p => slot (fun y z => V z y) p.1 p.2) atTop) ∧
      ∀ j (i : Fin 4),
        let V := shapeValue B i c h k x (K j)
        PhysicalFormula P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T V
          (shapeHeat B i c h k x (K j)) := by
  obtain ⟨K,hK⟩ := NTA.normalized_tensor_approximation (hA.trans_le hh) x hg hu hb
  exact ⟨K,hK,hK.heat_slots hg k,fun j i =>
    certificate_stable_physical_four S A hA hn T t hh c k x hx₀ hβ p (hK.sums j) i⟩

#print axioms stable_four_path_mark_integrable
#print axioms physical_formula
#print axioms certificate_stable_physical_four
#print axioms certificate_stable_physical_family
end Unified.DotTakeover.StableFourPhysical
