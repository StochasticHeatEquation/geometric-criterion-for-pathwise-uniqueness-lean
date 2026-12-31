import Unified.DotTakeover.StableAtomLimit
import Unified.DotTakeover.StableFourPhysical
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableKernelLimit
open Unified.Theory09 Unified.NG StableCylinder StableGrowth StableAtomLimit StableFourPhysical ShapeCutoff ShapeStableMean
open Unified.DotTakeover.ShapeGenerator Unified.DotTakeover.ShapeTransform Unified.Stable.Laplace
open _root_.Theory05.Walsh.Grid
open Polynomial

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}

set_option maxHeartbeats 1100000 in
theorem stable_mark_kernel_limit (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) (i : Fin 4)
    {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hm : ∀ j, Measurable (Function.uncurry (K j))) (hG : Measurable (Function.uncurry G))
    (hb : ∀ j y z, |K j y z| ≤ 1) (hGb : ∀ y z, |G y z| ≤ 1)
    (ht : ∀ y z, Tendsto (fun j => K j y z) atTop (𝓝 (G y z)))
    (hInt : let σ := shapeStop X u A (a.val*γ) n T t
      ∀ j, ∀ᵐ ω ∂P, IntegrableOn (physicalMark (shapeValue (Bsharp x₀ β p) i c h k x (K j)) X γ u ω)
        (before (endTime σ T ω)) (intensity a))
    (hJInt : let σ := shapeStop X u A (a.val*γ) n T t
      ∀ j, Integrable (markBill (fun _ => intensity a) (endTime σ T)
        (physicalMark (shapeValue (Bsharp x₀ β p) i c h k x (K j)) X γ u)) P) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let θ := endTime σ T
    let V := shapeValue (Bsharp x₀ β p) i c h k x G
    let Vn := fun j => shapeValue (Bsharp x₀ β p) i c h k x (K j)
    let J := markBill (fun _ => intensity a) θ (physicalMark V X γ u)
    let Jn := fun j => markBill (fun _ => intensity a) θ (physicalMark (Vn j) X γ u)
    (∀ᵐ ω ∂P, IntegrableOn (physicalMark V X γ u ω) (before (θ ω)) (intensity a)) ∧
    Integrable J P ∧ Tendsto (fun j => ∫ ω, Jn j ω ∂P) atTop (𝓝 (∫ ω, J ω ∂P)) := by
  intro σ θ V Vn J Jn
  have hσT (ω) : σ ω ≤ T := ((min_le_right ..).trans (min_le_left ..)).trans
    (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hstop (ω) : (θ ω : WithTop ℝ≥0) ≤ σ ω := (endTime_eq hσT ω).le
  have hfloor (ω) : (θ ω : WithTop ℝ≥0) ≤ floorStop (fun s => X s ω) A n :=
    (hstop ω).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨d,hd,hl⟩ := weight_floor hA hh x k hn
  obtain ⟨C,hC,hDom⟩ := remainder_uniform_cost hx₀ hβ p (hA.trans_le hh) k x hd
  obtain ⟨B,hB,hPaid⟩ := envelope_paid S 1 zero_le_one A n T t
  change ∀ ω, spent a (fun z => markField γ u (fun _ => (1:ℝ)) z.1 z.2) ω (θ ω) ≤ B at hPaid
  let E := (ENNReal.ofReal C * B).toReal
  have hS : ∀ᵐ ω ∂P, IntegrableOn (physicalMark V X γ u ω) (before (θ ω)) (intensity a) ∧
      Tendsto (fun j => Jn j ω) atTop (𝓝 (J ω)) ∧ ∀ j, ‖Jn j ω‖ ≤ E := by
    filter_upwards [S.paths.cadlag,ae_all_iff.mpr hInt] with ω hω hI
    let η := (intensity a).restrict (before (θ ω))
    let r := fun q : Point => markField γ u (fun _ => (1:ℝ)) ω q
    let w := fun q => C*(Stable.cost (r q)).toReal
    let Yn := fun j => physicalMark (Vn j) X γ u ω
    let Y := physicalMark V X γ u ω
    have hrm := markField_measurable S.paths.predictable γ (f:=fun _ => (1:ℝ)) measurable_const ω
    have hcost : (∫⁻ q, Stable.cost (r q) ∂η) ≤ B := hPaid ω
    have hw : Integrable w η := (integrable_toReal_of_lintegral_ne_top
      (cost_cont.measurable.comp hrm).aemeasurable (ne_top_of_le_ne_top hB.ne hcost)).const_mul _
    have hp : ∀ᵐ q ∂η, 0 < q.1 ∧ q.1 ≤ θ ω := by
      filter_upwards [ae_restrict_mem (before_meas _),ae_restrict_of_ae (no_fixed_time a 0)] with q hq hz
      exact ⟨lt_of_le_of_ne bot_le hz.symm,hq⟩
    have hp' : ∀ᵐ q ∂η, d ≤ mass (physLaw h k x (FiniteMeasure.toMeasure (Function.leftLim (fun s => X s ω) q.1))) := by
      filter_upwards [hp] with q hq
      rw [physLaw_mass (hA.trans_le hh) k x]
      exact hl _ (anchor_left hω hA hq.1 ((WithTop.coe_le_coe.mpr hq.2).trans (hfloor ω)))
    have hYn (j) : ∀ᵐ q ∂η, ‖Yn j q‖ ≤ w q := by
      filter_upwards [hp'] with q hq
      have hr : 0 ≤ r q := by unfold r markField; positivity
      rw [Real.norm_eq_abs]
      exact hDom c q.2.1 _ hq (K j) (hm j) (hb j) i _ hr
    have hlim : ∀ᵐ q ∂η, Tendsto (fun j => Yn j q) atTop (𝓝 (Y q)) := by
      filter_upwards [hp'] with q hq
      have hr : 0 ≤ r q := by unfold r markField; positivity
      exact remainder_pointwise_limit hx₀ hβ p c (hA.trans_le hh) k x q.2.1 _ hm hG hb hGb ht (hd.trans_le hq) i hr
    have hMeas := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hI j).aestronglyMeasurable) hlim
    have hYbound : ∀ᵐ q ∂η, ‖Y q‖ ≤ w q := by
      filter_upwards [hlim,ae_all_iff.mpr hYn] with q hl hb
      exact le_of_tendsto hl.norm (.of_forall hb)
    have hYI := hw.mono' hMeas hYbound
    refine ⟨hYI,tendsto_integral_of_dominated_convergence w
      (fun j => (hI j).aestronglyMeasurable) hw hYn hlim,?_⟩
    intro j
    have he : ‖Jn j ω‖ₑ ≤ ENNReal.ofReal C * B := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine le_trans ?_ (mul_le_mul_right hcost _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hYn j] with q hq
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hq).trans_eq ?_
      dsimp only [w]
      rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_toReal (cost_finite _)]
    simpa only [toReal_eNorm] using ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB).ne he
  have hJm := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hJInt j).aestronglyMeasurable)
    (hS.mono fun _ hw => hw.2.1)
  have hJb : ∀ᵐ ω ∂P, ‖J ω‖ ≤ E := by
    filter_upwards [hS] with ω hw
    exact le_of_tendsto hw.2.1.norm (.of_forall hw.2.2)
  exact ⟨hS.mono fun _ hs => hs.1,(integrable_const E).mono' hJm hJb,
    tendsto_integral_of_dominated_convergence (fun _ => E) (fun j => (hJInt j).aestronglyMeasurable)
      (integrable_const _) (fun j => hS.mono fun _ hw => hw.2.2 j) (hS.mono fun _ hw => hw.2.1)⟩

theorem value_unit_growth {B : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, 0 < z → |B z| ≤ M) (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ)
    {K : ℝ → ℝ → ℝ} (hKb : ∀ y z, |K y z| ≤ 1) (ρ : FiniteMeasure ℝ) (i : Fin 4) :
    |shapeValue B i c h k x K ρ| ≤ 2*M*Gaussian.pair ρ (Theory09.weight h k x) := by
  let v := readThree (Theory09.weight h k x) (profile c h k x) (weightedKernel h k x K) ρ
  have hz : 0 ≤ v 0 := integral_nonneg (weight_nonneg hh k x)
  have hl : |v 1| ≤ v 0 := profile_le c hh k x ρ
  have hq : |v 2| ≤ 1*(v 0)^2 := square_weighted_bound hh k x (by norm_num) hKb ρ
  change |four B i v| ≤ 2*M*v 0
  rcases hz.eq_or_lt with he|he
  · have h0 : v 0 = 0 := he.symm
    have h1 : v 1 = 0 := abs_eq_zero.mp (le_antisymm (hl.trans_eq h0) (abs_nonneg _))
    have h2 : v 2 = 0 := abs_eq_zero.mp (le_antisymm (hq.trans_eq (by simp [h0])) (abs_nonneg _))
    fin_cases i <;> simp [four,h0,h1,h2]
  · exact (four_growth hM (by norm_num : (0:ℝ) ≤ 1) hb he hl hq i).trans_eq (by ring)

theorem value_pointwise_limit {B : ℝ → ℝ} (c : ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ)
    {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hm : ∀ j, Measurable (Function.uncurry (K j))) (hG : Measurable (Function.uncurry G))
    (hb : ∀ j y z, |K j y z| ≤ 1) (hGb : ∀ y z, |G y z| ≤ 1)
    (ht : ∀ y z, Tendsto (fun j => K j y z) atTop (𝓝 (G y z))) (ρ : FiniteMeasure ℝ) (i : Fin 4) :
    Tendsto (fun j => shapeValue B i c h k x (K j) ρ) atTop (𝓝 (shapeValue B i c h k x G ρ)) := by
  let ν := physLaw h k x (ρ:Measure ℝ)
  let _ : IsFiniteMeasure ν := physLaw_finite hh k x _
  have hQ := quad_unit_limit ν hm hb ht
  let z := mass ν
  let L := lin ν (bellAt c h x)
  have hc : Continuous (fun q : ℝ => four B i (![z,L,q] : Vec 3)) := by
    fin_cases i
    · change Continuous (fun _ : ℝ => z*B z)
      exact continuous_const
    · change Continuous (fun _ : ℝ => B z*L)
      exact continuous_const
    · change Continuous (fun q : ℝ => B z*q/z)
      fun_prop
    · change Continuous (fun _ : ℝ => ∫ w in 0..z, B w)
      exact continuous_const
  have he (j) : shapeValue B i c h k x (K j) ρ = four B i (![z,L,quad ν (K j)] : Vec 3) := by
    unfold shapeValue
    rw [readThree_physLaw c hh k x ρ (hm j) (hb j)]
  have he' : shapeValue B i c h k x G ρ = four B i (![z,L,quad ν G] : Vec 3) := by
    unfold shapeValue
    rw [readThree_physLaw c hh k x ρ hG hGb]
  simp_rw [he,he']
  exact (hc.tendsto _).comp hQ

theorem stable_terminal_kernel_limit (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A)
    (n : ℕ) (T t : ℝ≥0) {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {B : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ z, 0 < z → |B z| ≤ M) (i : Fin 4)
    {K : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hm : ∀ j, Measurable (Function.uncurry (K j))) (hG : Measurable (Function.uncurry G))
    (hb : ∀ j y z, |K j y z| ≤ 1) (hGb : ∀ y z, |G y z| ≤ 1)
    (ht : ∀ y z, Tendsto (fun j => K j y z) atTop (𝓝 (G y z)))
    (hInt : let σ := shapeStop X u A (a.val*γ) n T t
      ∀ j, Integrable (fun ω => shapeValue B i c h k x (K j) (X (endTime σ T ω) ω)) P) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let Y := fun ω => shapeValue B i c h k x G (X (endTime σ T ω) ω)
    let Yn := fun j ω => shapeValue B i c h k x (K j) (X (endTime σ T ω) ω)
    Integrable Y P ∧ Tendsto (fun j => ∫ ω, Yn j ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  intro σ Y Yn
  have hMass := stable_shapeStop_totalMass_integrable S A hA n T t
  obtain ⟨_,W,hW,hwb⟩ := Test.heat (hA.trans_le hh) k x
  let w := fun ω => (2*M*W)*(X (endTime σ T ω) ω).mass
  have hw : Integrable w P := hMass.const_mul _
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => Yn j ω) atTop (𝓝 (Y ω)) :=
    ae_of_all _ fun ω => value_pointwise_limit c (hA.trans_le hh) k x hm hG hb hGb ht _ i
  have hYn (j) : ∀ᵐ ω ∂P, ‖Yn j ω‖ ≤ w ω := by
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    apply (value_unit_growth hM hBound c (hA.trans_le hh) k x (hb j) _ i).trans
    have he := Clock.pairing_bound (fun y => (hwb y).1) (X (endTime σ T ω) ω)
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (by positivity : 0 ≤ 2*M)).trans_eq ?_
    simp [w,mul_assoc]
  have hMeas := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hInt j).aestronglyMeasurable) hlim
  have hYbound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ w ω := by
    filter_upwards [hlim,ae_all_iff.mpr hYn] with ω hl hb
    exact le_of_tendsto hl.norm (.of_forall hb)
  exact ⟨hw.mono' hMeas hYbound,tendsto_integral_of_dominated_convergence w
    (fun j => (hInt j).aestronglyMeasurable) hw hYn hlim⟩

#print axioms stable_mark_kernel_limit
#print axioms value_unit_growth
#print axioms value_pointwise_limit
#print axioms stable_terminal_kernel_limit
end Unified.DotTakeover.StableKernelLimit
