import K3Square
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.Zoom
open White Cut Unified.Theory10 CriticalGeometry Unified.Theory06.Vague
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}


open Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
theorem squareW_tests_past (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (k : ℝ) {ψ : ℝ → ℝ} (cp : Continuous ψ)
    (sp : HasCompactSupport ψ) (he : 0 < ε) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      ,
      let Q := Theory05.Walsh.law P (squareW W sf r δ)
      ∀ (g : Fin 2 → Ω → ℝ → ℝ) 
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → P B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∀ i, (Q[|B₀]).real {w |
      ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
      ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
        ∫ x, ψ x * transform γ f (g i w) x|} < τ := by
  filter_upwards [white_tests_past hl hg' hf sf ha hc k cp sp he ht] with d h
  let b : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis
  intro δ hδ Ω m P _ F _ _ W r Q g μ X u sol mg ag B₀ mb pb mem
  obtain ⟨_,_,_,_,pr,hq,hp,comp,Z,hv⟩ := Classical.choose_spec (White.restart_sq W f.continuous sf r δ)
  letI : IsProbabilityMeasure Q := pr
  letI : (White.later F r).IsComplete Q := comp
  exact h δ hδ P F W r Q Z hq hp hv b g μ X u sol mg ag B₀ mb (fun hz => pb (hp hz)) mem
#print axioms squareW_tests_past
end SHEUnified.K3.Zoom
open ProbabilityTheory
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped ENNReal NNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable



open Unified White Zoom Theory05.Walsh Theory05.Levy Unified.Local19
theorem white_square_tail {k M τ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M) (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ (Ω : Type*) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
      (W : WhiteNoise P F) (r δ : ℝ≥0) (_ : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2))
      {f : AbsorptionSign.Test} (sf : HasCompactSupport (⇑f)) (_ : ∀ x, 0 ≤ f x)
      {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (_ : Gaussian.Solution W γ μ X u) (E : Set Ω),
      MeasurableSet[F r] E → (∀ᵐ w ∂P.restrict E, heatMoment (X r w) 128 ≤ M) →
      let Q := Theory05.Walsh.law P (squareW W sf r δ)
      (∫⁻ w in E, ENNReal.ofReal (zoomY δ k (X (r+δ) w)) ∂Q) ≤ ENNReal.ofReal (cost k M) * Q E ∧
      Q ({w | R < zoomY δ k (X (r+δ) w)} ∩ E) ≤ ENNReal.ofReal τ * Q E := by
  obtain ⟨R,rp,H⟩ := backward_tail hk hm ht
  refine ⟨R,rp,?_⟩
  intro Ω m P _ F _ _ W r δ hd f sf nf γ μ X u sol E me start Q
  obtain ⟨_,_,_,_,pr,hq,hp,comp,Z,hv⟩ := Classical.choose_spec (White.restart_sq W f.continuous sf r δ)
  letI : IsProbabilityMeasure Q := pr
  letI : (White.later F r).IsComplete Q := comp
  let T := (128-127*(δ:ℝ)).toNNReal
  have et : (T:ℝ) = 128-127*(δ:ℝ) := Real.coe_toNNReal _ (by linarith [hd.2])
  have lt : δ < T := NNReal.coe_lt_coe.mp (by rw [et]; linarith [hd.2])
  obtain ⟨J,σ,z,rc,ls,mj,dom⟩ := reversed_white sol r T δ lt sf nf Z hq hv
  have me₀ : MeasurableSet[(White.later F r) 0] E := by
    rwa [White.later,Unified.Shift.const,add_zero]
  have mx (s) : Measurable (X s) := (sol.paths.adapted s).mono (F.le _) le_rfl
  refine H Ω Q (White.later F r) E δ hd (fun s => X (r+s)) J σ me₀ (mx _) (mx _) ?_ z rc ls mj ?_
  · rw [add_zero]
    exact (Measure.AbsolutelyContinuous.restrict hq E).ae_le start
  intro s hs
  have hh := dom s hs
  rw [et] at hh
  rw [add_zero]
  exact hh
#print axioms white_square_tail
end SHEUnified.K3.Physical
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
open White Cut Zoom Unified.Stable Unified.Theory10 Group13.Band
open Unified.Local19 Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {f : AbsorptionSign.Test} {r δ : ℝ≥0} {E : Set Ω}
open Unified.Theory06.Vague Physical
variable {γ k : ℝ}

theorem square_past_mass (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f))
    (δ : ℝ≥0) (me : MeasurableSet[F r] E) :
    Theory05.Walsh.law P (squareW W sf r δ) E = P E := by
  obtain ⟨pos,ml,_,h⟩ := squareW_spec W sf r δ
  have i : Integrable (squareW W sf r δ) P := by
    by_contra bad
    have e := (h univ MeasurableSet.univ).1
    rw [setIntegral_univ,integral_undef bad] at e
    simp at e
  rw [Theory05.Walsh.law,withDensity_apply _ (F.le _ _ me),← ofReal_integral_eq_lintegral_ofReal
    i.integrableOn (ae_of_all _ fun w => (pos w).le),(h E me).1,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P E)]

theorem sq_past (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f))
    (r δ : ℝ≥0) (me : MeasurableSet[F r] E) :
    IsProbabilityMeasure (Theory05.Walsh.law P (squareW W sf r δ)) ∧
    Theory05.Walsh.law P (squareW W sf r δ) E = P E := by
  obtain ⟨_,_,_,_,pr,_⟩ := Classical.choose_spec (White.restart_sq W f.continuous sf r δ)
  exact ⟨pr,square_past_mass W sf δ me⟩

#print axioms square_past_mass
#print axioms sq_past
theorem fixed_square (W : WhiteNoise P F) (hl : 1/2 ≤ γ) (hg : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f)) (hk : 0 ≤ k)
    (r : ℝ≥0) (g : Fin 2 → Ω → ℝ → ℝ) (μ : Fin 2 → FiniteMeasure ℝ)
    (X : Fin 2 → Paths.Process Ω) (u : Fin 2 → Paths.Field Ω)
    (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i))
    (mg : ∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i)))
    (ag : ∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) :
    (∀ (ψ : ℝ → ℝ), Continuous ψ → HasCompactSupport ψ →
      ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ δ : ℝ≥0, (δ:ℝ) = d → ∀ hd : 0 < δ,
      let Q := Theory05.Walsh.law P (squareW W sf r δ)
      ∀ i, Q.real {w |
        ε ≤ |(∫ x, ψ x ∂(X i (r+δ) w : Measure ℝ)) - ∫ x, ψ x * transform γ f (g i w) x| ∨
        ε ≤ |(∫ x, ψ x ∂(zoomState (X i (r+δ) w) (1-d) k 0 : Measure ℝ)) -
          ∫ x, ψ x * transform γ f (g i w) x|} < τ) ∧
    (∀ τ : ℝ, 0 < τ → ∃ R > (0:ℝ), ∀ δ : ℝ≥0, ∀ hd : 0 < δ, (δ:ℝ) ≤ 1/2 →
      let Q := Theory05.Walsh.law P (squareW W sf r δ)
      ∀ i, Q.real {w | R < zoomY δ k (X i (r+δ) w)} < τ) := by
  have cuts {τ : ℝ} (hτ : 0 < τ) := cut_both (P:=P) g mg (fun i => (ag i).mono fun _ h => ⟨h.1,h.2.1⟩) hτ
  constructor
  · intro ψ cp sp ε τ he ht
    obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
    filter_upwards [squareW_tests_past hl hg hf sf ha hc k cp sp he (half_pos ht)] with d H
    intro δ hδ hd Q i
    obtain ⟨pr,eq⟩ := sq_past W sf r δ me
    letI : IsProbabilityMeasure Q := pr
    exact discard_cond (Q:=Q) (F.le r _ me) (eq.trans_ne pe)
      ((same_compl (F.le r _ me) eq).trans_lt small)
      (H δ hδ P F W r g μ X u sol mg ag E me pe mem i)
  intro τ ht
  obtain ⟨A,M,E,hm,me,pe,small,hc,ha,mem⟩ := cuts ht
  obtain ⟨R,rp,H⟩ := white_square_tail hk hm (half_pos ht)
  refine ⟨R,rp,?_⟩
  intro δ hd hδ Q i
  obtain ⟨pr,eq⟩ := sq_past W sf r δ me
  letI : IsProbabilityMeasure Q := pr
  have start : ∀ᵐ w ∂P.restrict E, heatMoment (X i r w) 128 ≤ M := by
    rw [ae_restrict_iff' (F.le _ _ me)]
    filter_upwards [ag i,mem i] with w hw hwm hwE
    exact (heat_start hw.1 hw.2.1 hw.2.2).trans_le (ha _ (hwm hwE)).2.2
  have bound := H Ω P F W r δ ⟨NNReal.coe_pos.mpr hd,hδ⟩ sf hf (sol i) E me start
  exact discard_tail (Q:=Q) ht ((same_compl (F.le r _ me) eq).trans_lt small) bound.2
#print axioms fixed_square
end SHEUnified.K3.Fixed