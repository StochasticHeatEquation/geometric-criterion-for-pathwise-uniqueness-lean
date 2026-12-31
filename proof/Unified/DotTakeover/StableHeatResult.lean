import Unified.DotTakeover.StableFourPhysical
import Unified.DotTakeover.NGL.Cusp
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial Unified.Stable
open scoped NNReal ENNReal
namespace Unified.DotTakeover.StableHeatResult
open Unified.Theory09 Unified.NG Unified.NGL Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform StableCylinder StableGrowth StableFour StableFourPhysical ShapeCutoff
open Unified.Stable.Laplace
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {γ : ℝ} [F.IsRightContinuous] [F.IsComplete P]

theorem cylinder_heat_integrable {V H : FiniteMeasure ℝ → ℝ} (hv : Cylinder V H)
    (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A) (n : ℕ) (T t : ℝ≥0) :
    Integrable (fun q => H (preState X q)) (stopped P (shapeStop X u A (a.val*γ) n T t)) := by
  obtain ⟨d,f,φ,hf,hφ,he,hd⟩ := hv
  let σ := shapeStop X u A (a.val*γ) n T t
  let ν := stopped P σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths hA _ n T t
  have : IsFiniteMeasure ν := stopped_finite hσ (t := t) (fun _ => min_le_left ..)
  have hD : (fun ρ => fderiv ℝ φ (origin ρ f) (heatVector f ρ)) = H :=
    funext fun ρ => (directional_eq hφ _ _).symm.trans (hd ρ).deriv
  let Y := fun q => origin (preState X q) f
  let R := fun q => heatVector f (preState X q)
  let Y' := fun q => fun i => weightedMass u (f i) q
  let R' := fun q => fun i => (1/2:ℝ) * weightedMass u (deriv (deriv (f i))) q
  have hYm : Measurable Y' := by
    apply Measurable.of_eval
    exact fun i => weightedMass_measurable S.paths.predictable (hf i).1.continuous.measurable
  have hRm : Measurable R' := by
    apply Measurable.of_eval
    intro i
    have hf'' : Continuous (deriv (deriv (f i))) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (hf i).1).2).2.continuous
    exact (weightedMass_measurable S.paths.predictable hf''.measurable).const_mul _
  have hY : Y =ᵐ[ν] Y' := by
    filter_upwards [stopped_left S.paths σ] with q hq
    funext i
    exact (hq (f i)).symm
  have hR : R =ᵐ[ν] R' := by
    filter_upwards [stopped_left S.paths σ] with q hq
    funext i
    exact congrArg ((1/2:ℝ) * ·) (hq (deriv (deriv (f i)))).symm
  have hm : AEStronglyMeasurable (fun q => H (preState X q)) ν := by
    have hcont : Continuous (fun p : Vec d × Vec d => fderiv ℝ φ p.1 p.2) :=
      ((first_cont hφ).continuous.comp continuous_fst).clm_apply continuous_snd
    apply (hcont.measurable.comp (hYm.prodMk hRm)).aestronglyMeasurable.congr
    filter_upwards [hY,hR] with q hq hr
    change fderiv ℝ φ (Y' q) (R' q) = H (preState X q)
    rw [← hq,← hr]
    exact congrFun hD _
  obtain ⟨L,hL,hb,_⟩ := cutFamily_bounds (fun i => test_bounded (hf i))
  let C := L*(n:ℝ)+1
  have hC : 0 < C := by positivity
  obtain ⟨M,hM⟩ := vectorCut_bounded hφ C hC
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM.first 0)
  apply Integrable.of_bound hm (M*(L*(n:ℝ)))
  filter_upwards [stopped_state S.paths hA (a.val*γ) n T t] with q hq
  let ρ := preState X q
  have hy : ‖origin ρ f‖ ≤ L*(n:ℝ) :=
    (pairVector_bound f ρ hL (fun i x => (hb i x).1)).trans (mul_le_mul_of_nonneg_left hq.1 hL)
  have hr : ‖heatVector f ρ‖ ≤ L*(n:ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖(1/2:ℝ)*Gaussian.pair ρ (deriv (deriv (f i)))‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
      ((Clock.pairing_bound (fun x => (hb i x).2) ρ).trans (mul_le_mul_of_nonneg_left hq.1 hL))
  have hM' : ‖fderiv ℝ φ (origin ρ f)‖ ≤ M := by
    rw [← (vectorCut_jets (φ := φ) C hC (show ‖origin ρ f‖ < C from hy.trans_lt (by dsimp [C]; linarith))).2.1]
    exact hM.first _
  rw [← congrFun hD ρ]
  exact ((fderiv ℝ φ (origin ρ f)).le_opNorm (heatVector f ρ)).trans
    (mul_le_mul hM' hr (norm_nonneg _) hM0)

theorem stable_four_heat_integrable (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {B : ℝ → ℝ} (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z)
    {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (i : Fin 4) :
    Integrable (fun q => shapeHeat B i c h k x K (preState X q))
      (stopped P (shapeStop X u A (a.val*γ) n T t)) := by
  let w := Theory09.weight h k x
  let v := profile c h k x
  let U := weightedKernel h k x K
  let φ := four B i
  have hw : Test w := Test.heat (hA.trans_le hh) _ _
  have hv : Test v := hw.mul (Test.bellAt c h x)
  have hU := weighted_smooth hk h k x
  obtain ⟨d,hd,hl⟩ := weight_floor hA hh x k hn
  obtain ⟨ψ,hψ,he⟩ := extend_positive (four_smooth hB hm hi i) hd
  have hI := cylinder_heat_integrable (three_cylinder hw hv hU hψ) S A hA n T t
  exact hI.congr ((stopped_state S.paths hA (a.val*γ) n T t).mono fun q hq =>
    directional_congr (he _ (hl _ hq.2)) _)

def Result (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a : Index) (γ : ℝ) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (B : ℝ → ℝ) (i : Fin 4)
    (c h k x : ℝ) (K : ℝ → ℝ → ℝ) (s : ℝ) :=
  let ν := stopped P σ
  let V := shapeValue B i c h k x K
  let Y := fun ω => V (X (endTime σ T ω) ω)
  let E := fun q => baseHeat B i c h k x K (preState X q)
  let J := markBill (fun _ => intensity a) (endTime σ T) (physicalMark V X γ u)
  Integrable Y P ∧ Integrable E ν ∧ Integrable J P ∧
    (∀ᵐ ω ∂P, IntegrableOn (physicalMark V X γ u ω) (before (endTime σ T ω)) (intensity a)) ∧
    (∫ ω, Y ω ∂P) - V μ = ((∫ q, E q ∂ν) + flag i*s) + ∫ ω, J ω ∂P

theorem finite_result (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) {K : ℝ → ℝ → ℝ}
    (hk : SmoothSum K) (i : Fin 4)
    (hi : Integrable (slotTerm X u (Bsharp x₀ β p) h k x K)
      (stopped P (shapeStop X u A (a.val*γ) n T t))) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    Result P μ X u a γ σ T B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  intro σ B
  let E := fun v => baseHeat B i c h k x K (preState X v)
  let H := fun v => shapeHeat B i c h k x K (preState X v)
  let J := slotTerm X u B h k x K
  obtain ⟨hy,hheat,hmarks,he⟩ := certificate_stable_four S A hA hn T t hh c k x hx hβ p hk i
  obtain ⟨hcB,hmB,hiB,M,hM,hB⟩ := Bsharp_regular hx hβ p
  have hmarkI := stable_four_path_mark_integrable S A hA hn T t hh c k x hcB hmB hiB hM
    (fun z hz => (hB z hz).1) hk i
  have hH := stable_four_heat_integrable S A hA hn T t hh c k x hcB hmB hiB hk i
  have hσT (ω) : σ ω ≤ T := ((min_le_right ..).trans (min_le_left ..)).trans
    (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  obtain ⟨_,hF⟩ := stopped_fubini (shapeStop_time S.paths hA (a.val*γ) n T t) hσT hH
  obtain ⟨d,hδ,hl⟩ := weight_floor hA hh x k hn
  have heq : H =ᵐ[stopped P σ] fun v => E v + flag i * J v := by
    filter_upwards [stopped_state S.paths hA (a.val*γ) n T t,stopped_left S.paths σ] with v hv hr
    have hz := hδ.trans_le (hl _ hv.2)
    unfold H E J slotTerm coeff
    rw [hr]
    exact actual_heat_eq hx hβ p c K hz i
  have hJ : Integrable (fun v => flag i * J v) (stopped P σ) := hi.const_mul _
  have hE : Integrable E (stopped P σ) := (hH.sub hJ).congr
    (heq.mono fun v hv => sub_eq_iff_eq_add.mpr hv)
  have hsplit : (∫ v, H v ∂stopped P σ) = (∫ v, E v ∂stopped P σ) +
      flag i * (∫ v, J v ∂stopped P σ) :=
    (integral_congr_ae heq).trans ((integral_add hE hJ).trans
      (congrArg (_ + ·) (integral_const_mul _ _)))
  refine ⟨hy,hE,hmarks,hmarkI,?_⟩
  dsimp only at he ⊢
  rw [hF,hsplit] at he
  linarith

#print axioms cylinder_heat_integrable
#print axioms stable_four_heat_integrable
#print axioms finite_result
end Unified.DotTakeover.StableHeatResult
