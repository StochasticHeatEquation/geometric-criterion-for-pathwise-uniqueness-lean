import Unified.DotTakeover.StableFloor
import Unified.DotTakeover.StableCylinder
import Unified.DotTakeover.StableGrowth
import Unified.DotTakeover.NG.Certificate
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableFour
open Unified.Theory09 Unified.NG StableFloor StableCylinder StableGrowth
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

theorem formula_congr {V H V' H' : FiniteMeasure ℝ → ℝ}
    {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (h : StableFormula P μ X u a γ σ T V H)
    (he : ∀ᵐ ω ∂P, V (X (endTime σ T ω) ω) - V μ =
      V' (X (endTime σ T ω) ω) - V' μ)
    (hH : (fun ω => ∫ s in Ioc (0:ℝ) (endTime σ T ω:ℝ), H (preState X (ω,s))) =ᵐ[P]
      fun ω => ∫ s in Ioc (0:ℝ) (endTime σ T ω:ℝ), H' (preState X (ω,s)))
    (hJ : markBill (fun _ => intensity a) (endTime σ T) (physicalMark V X γ u) =ᵐ[P]
      markBill (fun _ => intensity a) (endTime σ T) (physicalMark V' X γ u)) :
    StableFormula P μ X u a γ σ T V' H' := by
  obtain ⟨hi,hj,hk,hv⟩ := h
  let Y := fun ω => V (X (endTime σ T ω) ω)
  let Y' := fun ω => V' (X (endTime σ T ω) ω)
  have he' : (fun ω => Y ω - V μ + V' μ) =ᵐ[P] Y' :=
    he.mono fun ω h => eq_sub_iff_add_eq.mp h
  have hy : Integrable Y' P :=
    ((hi.sub (integrable_const (V μ))).add (integrable_const (V' μ))).congr he'
  refine ⟨hy,hj.congr hH,hk.congr hJ,?_⟩
  have hx : (∫ ω, Y ω - V μ ∂P) = ∫ ω, Y' ω - V' μ ∂P := integral_congr_ae he
  rw [integral_sub hi (integrable_const _),integral_sub hy (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at hx
  dsimp only at hv
  dsimp only
  rw [← integral_congr_ae hH,← integral_congr_ae hJ]
  linarith

theorem remainder_congr {V W : FiniteMeasure ℝ → ℝ} {ρ : FiniteMeasure ℝ} {y r : ℝ}
    (hr : 0 ≤ r) (h : ∀ b : ℝ, 0 ≤ b → V (move ρ y b) = W (move ρ y b))
    (h0 : V ρ = W ρ) : physicalRemainder V ρ y r = physicalRemainder W ρ y r := by
  have h₁ : rightFirst V ρ y = rightFirst W ρ y := by
    apply Filter.EventuallyEq.derivWithin_eq
    · exact (show ∀ᶠ b in 𝓝[Ici (0:ℝ)] 0, 0 ≤ b from self_mem_nhdsWithin).mono fun b hb => h b hb
    · exact h 0 le_rfl
  unfold physicalRemainder
  rw [h r hr,h0,h₁]

theorem anchorTest {A : ℝ} (hA : 0 < A) : ShapeCutoff.BoundedTest (heatKernel (A/2)) := by
  have h := test_bounded (Test.heat (show 0 < A/2 by positivity) 0 0)
  have he : weight (A/2) 0 0 = heatKernel (A/2) := by
    funext y
    simp [Unified.Theory09.weight,heatKernel_neg]
  simpa only [he] using h

theorem stable_four (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {B : ℝ → ℝ} (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ z, 0 < z → |B z| ≤ M)
    {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    let V := shapeValue B i c h k x K
    StableFormula P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T V
      (shapeHeat B i c h k x K) := by
  intro V
  let w := weight h k x
  let v := profile c h k x
  let U := weightedKernel h k x K
  let φ := four B i
  let R := readThree w v U
  let L := heatThree w v U
  have hw : Test w := Test.heat (hA.trans_le hh) _ _
  have hv : Test v := hw.mul (Test.bellAt c h x)
  have hU : SmoothSum U := weighted_smooth hk h k x
  obtain ⟨d,hd,hl⟩ := weight_floor hA hh x k hn
  let ψ := extension d φ
  have hψ : ContDiff ℝ 2 ψ := extension_smooth (four_smooth hB hm hi i) hd
  obtain ⟨C,hC,hg⟩ := extension_four_growth hM hBound c (hA.trans_le hh) k x hk hd i
  have hF := cylinder_stable_ito (three_cylinder hw hv hU hψ) S A hA n T t hC hg
  have hc (ρ : FiniteMeasure ℝ) (hρ : 1/(n:ℝ) ≤ anchor A ρ) :
      ψ =ᶠ[𝓝 (R ρ)] φ := extension_local hd (hl ρ hρ)
  let σ := shapeStop X u A (a.val*γ) n T t
  let θ := endTime σ T
  have hσT (ω) : σ ω ≤ T := ((min_le_right ..).trans (min_le_left ..)).trans
    (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hstop (ω) : (θ ω : WithTop ℝ≥0) ≤ σ ω := (endTime_eq hσT ω).le
  have hfloor (ω) : (θ ω : WithTop ℝ≥0) ≤ floorStop (fun s => X s ω) A n :=
    (hstop ω).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  apply formula_congr hF
  · filter_upwards [stable_terminal_floor S hA (anchorTest hA) n T t] with ω hω
    rcases hω with ht|⟨ht,hμ⟩
    · rw [ht,sub_self,sub_self]
    · exact congrArg₂ (· - ·) (hc _ ht).eq_of_nhds (hc _ hμ).eq_of_nhds
  · filter_upwards [S.paths.cadlag] with ω hω
    apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards with s hs
    have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hst : s.toNNReal ≤ θ ω := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hpre := anchor_left hω hA hs0 ((WithTop.coe_le_coe.mpr hst).trans (hfloor ω))
    exact directional_congr (hc _ hpre) _
  · filter_upwards [S.paths.cadlag] with ω hω
    unfold markBill
    apply setIntegral_congr_ae (Unified.Stable.Laplace.before_meas _)
    have hzero : ∀ᵐ p ∂intensity a, p.1 ≠ 0 := by simpa [ae_iff] using time_fibre_null a 0
    filter_upwards [hzero] with p hp0 hp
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

open Unified.DotTakeover.ShapeTransform
open Polynomial
theorem certificate_stable_four (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    let B := Bsharp x₀ β p
    let V := shapeValue B i c h k x K
    StableFormula P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T V
      (shapeHeat B i c h k x K) := by
  obtain ⟨hc,hm,hi,M,hM,hB⟩ := Bsharp_regular hx₀ hβ p
  exact stable_four S A hA hn T t hh c k x hc hm hi hM (fun z hz => (hB z hz).1) hk i

#print axioms formula_congr
#print axioms remainder_congr
#print axioms anchorTest
#print axioms stable_four
#print axioms certificate_stable_four
open scoped ContDiff in
theorem certificate_stable_family (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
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
        StableFormula P μ X u a γ (shapeStop X u A (a.val*γ) n T t) T V
          (shapeHeat B i c h k x (K j)) := by
  obtain ⟨K,hK⟩ := NTA.normalized_tensor_approximation (hA.trans_le hh) x hg hu hb
  exact ⟨K,hK,hK.heat_slots hg k,fun j i =>
    certificate_stable_four S A hA hn T t hh c k x hx₀ hβ p (hK.sums j) i⟩

#print axioms certificate_stable_family
end Unified.DotTakeover.StableFour
