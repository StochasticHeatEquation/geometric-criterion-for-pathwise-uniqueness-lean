import Unified.DotTakeover.StableSharpResult
import Unified.DotTakeover.StableSharpMeas
import Unified.DotTakeover.NGL.Density
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial Unified.Stable
open scoped NNReal ENNReal
namespace Unified.DotTakeover.StableFinal
open Unified.Theory09 Unified.NG Unified.NGL Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform StableCylinder StableRate StableSharpMeas
open Unified.Stable.Laplace

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {γ : ℝ} [F.IsRightContinuous] [F.IsComplete P]

omit m in
theorem remainder_eq (X : Paths.Process Ω) (x₀ β : ℝ) (p : Polynomial ℝ) (c h k x : ℝ)
    (i : Fin 4) (v : ((Ω × ℝ) × ℝ) × ℝ) :
    physicalRemainder (value (Bsharp x₀ β p) i c h k x) (preState X v.1.1) v.1.2 v.2 =
      actualRemainder X x₀ β p c h k x i v := by
  let V := value (Bsharp x₀ β p) i c h k x
  let ρ := preState X v.1.1
  let y := v.1.2
  have h0 : move ρ y 0 = ρ := by
    apply FiniteMeasure.toMeasure_injective
    simp [move]
  change V (move ρ y v.2)-V ρ-v.2*rightFirst V ρ y =
    V (move ρ y v.2)-V (move ρ y 0)-v.2*rightFirst V ρ y
  rw [h0]

theorem heat_ae (S : LocalSolution D γ μ X u) (σ : Ω → WithTop ℝ≥0)
    {h : ℝ} (hh : 0 < h) (c k x : ℝ) (B : ℝ → ℝ) (i : Fin 4) :
    physicalHeat X u B i c h k x =ᵐ[stopped P σ] fun v =>
      baseHeat B i c h k x (sharp c h x) (preState X v) + flag i * sharpSlot X u B c h k x v := by
  filter_upwards [stopped_left S.paths σ] with v hv
  simp only [physicalHeat,law_mass hh,law_lin hh,
    law_quad hh k x c original_good (fun _ _ => rfl) (sharp_good c h x),sharpSlot,coeff]
  rw [hv]
  exact heat_split B _ _ _ _ _ _ i

def jumpIntegrand (a : Index) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ x₀ β : ℝ) (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ)
    (v : ((Ω × ℝ) × ℝ) × ℝ) :=
  rate u (a.val*γ) v.1 * actualRemainder X x₀ β p c h k x i v

def jumpRate (a : Index) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ x₀ β : ℝ) (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  ∫ y, ∫ b, jumpIntegrand a X u γ x₀ β p i c h k x ((v,y),b) ∂marks a

def generator (a : Index) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ x₀ β : ℝ) (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  physicalHeat X u (Bsharp x₀ β p) i c h k x v + jumpRate a X u γ x₀ β p i c h k x v

theorem jumpRate_eq (a : Index) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ x₀ β : ℝ) (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) (ω : Ω) (s : ℝ) :
    jumpRate a X u γ x₀ β p i c h k x (ω,s) =
      spatialGenerator a (value (Bsharp x₀ β p) i c h k x) X γ u ω s := by
  unfold jumpRate spatialGenerator
  apply integral_congr_ae
  filter_upwards with y
  simp only [jumpIntegrand,rate,leftField,← remainder_eq,integral_const_mul]

set_option maxHeartbeats 1000000 in
theorem stable_physical (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let ν := stopped P σ
    let B := Bsharp x₀ β p
    let V := value B i c h k x
    let Y := fun ω => V (X (endTime σ T ω) ω)
    let H := physicalHeat X u B i c h k x
    let J := jumpIntegrand a X u γ x₀ β p i c h k x
    Integrable Y P ∧ Integrable H ν ∧ Integrable J ((ν.prod volume).prod (marks a)) ∧
      (∫ ω, Y ω ∂P) - V μ = (∫ v, H v ∂ν) + ∫ v, J v ∂(ν.prod volume).prod (marks a) := by
  intro σ ν B V Y H J
  obtain ⟨hs,hy,hd,hq,hqp,he⟩ := StableSharpResult.sharp_result S A hA hn T t hh hc k x hx hβ p i
  have hv := value_eq (hA.trans_le hh) k x c B i
  rw [← hv] at hy hq hqp he
  have hh' := heat_ae S σ (hA.trans_le hh) c k x B i
  have hH : Integrable H ν := (hd.add (hs.const_mul (flag i))).congr hh'.symm
  have hJ : Integrable J ((ν.prod volume).prod (marks a)) :=
    stable_all_four_remainder_integrable S.toSolution hA hh hx hβ p c k x hn T t i
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths hA (a.val*γ) n T t
  have hσT (ω) : σ ω ≤ T := ((min_le_right ..).trans (min_le_left ..)).trans
    (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hR : Integrable (jumpRate a X u γ x₀ β p i c h k x) ν :=
    hJ.integral_prod_left.integral_prod_left
  obtain ⟨hpath,hfub⟩ := stopped_fubini hσ hσT hR
  have hm : ∀ ρ y, Measurable (physicalRemainder V ρ y) := by
    intro ρ y
    change Measurable (physicalRemainder (value B i c h k x) ρ y)
    rw [hv]
    exact physicalRemainder_general_meas hx hβ p c (hA.trans_le hh) k x (sharp_good c h x) i ρ y
  have hpathEq : (markBill (fun _ => intensity a) (endTime σ T) (physicalMark V X γ u)) =ᵐ[P]
      fun ω => ∫ s in Ioc (0:ℝ) (endTime σ T ω:ℝ), jumpRate a X u γ x₀ β p i c h k x (ω,s) := by
    filter_upwards [hqp] with ω hω
    change IntegrableOn (physicalMark V X γ u ω) (before (endTime σ T ω)) (intensity a) at hω
    unfold markBill
    rw [(spatialGenerator_markBill hm ω _ hω).2.symm]
    apply integral_congr_ae
    filter_upwards with s
    exact (jumpRate_eq a X u γ x₀ β p i c h k x ω s).symm
  have hJmean : (∫ ω, markBill (fun _ => intensity a) (endTime σ T) (physicalMark V X γ u) ω ∂P) =
      ∫ v, J v ∂(ν.prod volume).prod (marks a) := by
    rw [integral_congr_ae hpathEq,hfub,integral_prod J hJ,
      integral_prod _ hJ.integral_prod_left]
    rfl
  refine ⟨hy,hH,hJ,he.trans ?_⟩
  rw [integral_congr_ae hh',integral_add hd (hs.const_mul (flag i)),integral_const_mul,hJmean]

set_option maxHeartbeats 1000000 in
theorem stable_stopped_shape_generator (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let V := value (Bsharp x₀ β p) i c h k x
    let Y := fun ω => V (X (endTime σ t ω) ω)
    let Y₀ := fun ω => V (X 0 ω)
    let G := generator a X u γ x₀ β p i c h k x
    let I := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)
    Integrable Y P ∧ Integrable Y₀ P ∧ Integrable G (stopped P σ) ∧ Integrable I P ∧
      (∫ ω, Y ω ∂P) - (∫ ω, Y₀ ω ∂P) = ∫ ω, I ω ∂P := by
  intro σ V Y Y₀ G I
  let ν := stopped P σ
  let H := physicalHeat X u (Bsharp x₀ β p) i c h k x
  let J := jumpIntegrand a X u γ x₀ β p i c h k x
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths hA (a.val*γ) n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have hσT (ω) : σ ω ≤ T := ((min_le_right ..).trans (min_le_left ..)).trans
    (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hθ : endTime σ T = endTime σ t := by
    funext ω
    exact WithTop.coe_injective ((endTime_eq hσT ω).trans (endTime_eq ht ω).symm)
  have : IsFiniteMeasure ν := stopped_finite hσ ht
  obtain ⟨hy,hh',hj,he⟩ := stable_physical S A hA hn T t hh hc k x hx hβ p i
  change Integrable (fun ω => V (X (endTime σ T ω) ω)) P at hy
  change (∫ ω, V (X (endTime σ T ω) ω) ∂P) - V μ = _ at he
  rw [hθ] at hy he
  have hi : Integrable (fun v => ∫ y, ∫ b, J ((v,y),b) ∂marks a) ν :=
    hj.integral_prod_left.integral_prod_left
  have hg : Integrable G ν := hh'.add hi
  obtain ⟨hI,he'⟩ := stopped_fubini hσ ht hg
  have hz : Y₀ =ᵐ[P] fun _ => V μ := S.paths.initial.mono fun _ hω => congrArg V hω
  refine ⟨hy,(integrable_const _).congr hz.symm,hg,hI,?_⟩
  rw [integral_congr_ae hz,integral_const,probReal_univ,one_smul]
  refine he.trans (Eq.trans ?_ he'.symm)
  change _ = ∫ v, H v + (∫ y, ∫ b, J ((v,y),b) ∂marks a) ∂ν
  rw [integral_add hh' hi,integral_prod J hj,integral_prod _ hj.integral_prod_left]

theorem physicalHeat_density (S : LocalSolution D γ μ X u) (σ : Ω → WithTop ℝ≥0)
    {h : ℝ} (hh : 0 < h) (c k x : ℝ) (B : ℝ → ℝ) (i : Fin 4) :
    physicalHeat X u B i c h k x =ᵐ[stopped P σ] densityHeat X u B i c h k x := by
  filter_upwards [actual_left_pairings S.paths σ c h k x hh,stopped_left S.paths σ] with v hP hv
  obtain ⟨hm,hL,hQ⟩ := hP
  unfold physicalHeat law densityHeat
  dsimp only
  rw [hm,hL originalG originalG_meas,hQ originalK originalK_meas,
    hv (deriv (deriv (weight h k x))),hv (deriv (deriv (NG.profile c h k x)))]
  rfl

theorem generator_density (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c : ℝ) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let B := Bsharp x₀ β p
    generator a X u γ x₀ β p i c h k x =ᵐ[stopped P σ] fun v =>
      densityHeat X u B i c h k x v +
      ∫ y, rate u (a.val*γ) (v,y) *
        (∫ b, densityRemainder u x₀ β p c h k x i ((v,y),b) ∂marks a) := by
  intro σ B
  have hz := (shape_coefficients S.paths hA hh (a.val*γ) k x hn T t).1
  have hq := actualRemainder_ae_density S.paths σ (marks a) ((marks_pos a).mono fun _ h => h.le) hx hβ p
    c h k x (hA.trans_le hh) hz i
  have hq' := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hq)
  filter_upwards [physicalHeat_density S σ (hA.trans_le hh) c k x B i,hq'] with v hv hq'
  apply congrArg₂ (· + ·) hv
  unfold jumpRate
  apply integral_congr_ae
  filter_upwards [hq'] with y hy
  unfold jumpIntegrand
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with b hb
  exact congrArg (rate u (a.val*γ) (v,y) * ·) hb

#print axioms remainder_eq
#print axioms stable_physical
#print axioms stable_stopped_shape_generator
#print axioms generator_density
end Unified.DotTakeover.StableFinal
