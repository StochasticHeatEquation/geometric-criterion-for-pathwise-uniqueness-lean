import K3LiftTail
open ProbabilityTheory
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped ENNReal NNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable


open Unified Unified.Stable Unified.Tail Group13.Band SHEClosed.Actual.Tight Cut
open scoped InnerProductSpace

open Unified.Local19 White Group13.Absorbing Unified.Theory10 Zoom
theorem stable_tail_actual {k M τ : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ M) (ht : 0 < τ) :
    ∃ R > (0:ℝ), ∀ (Ω : Type*) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
      {a : Index} (D : MarkedPRM a P F) (r δ : ℝ≥0) (hd : 0 < δ) (_ : (δ:ℝ) ∈ Ioc (0:ℝ) (1/2))
      {f : AbsorptionSign.Test} (sf : HasCompactSupport (⇑f)) (nf : ∀ x, 0 ≤ f x)
      {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (_ : LocalSolution D γ μ X u) (E : Set Ω),
      MeasurableSet[F r] E → (∀ᵐ w ∂P.restrict E, heatMoment (X r w) 128 ≤ M) →
      let V := shiftedD D r
      let B := remove a 0 δ hd f.continuous sf nf
      let Q := P.withDensity (fun w => ENNReal.ofReal (L V B w))
      Q ({w | R < zoomY δ k (X (r+δ) w)} ∩ E) ≤ ENNReal.ofReal τ * Q E := by
  obtain ⟨R,rp,H⟩ := restricted_tail hk hm ht
  refine ⟨R,rp,?_⟩
  intro Ω m P _ F _ _ a D r δ hp hd f sf nf γ μ X u sol E me start V B Q₀

  unfold Q₀
  rw [(commonN_spec D sf nf r δ hp).2.2.2]
  let Q := P[|absent V B]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  have le : m ≤ ambient Q := fun S hS => (show MeasurableSet S from hS).nullMeasurableSet
  let T := (128-127*(δ:ℝ)).toNNReal
  have et : (T:ℝ) = 128-127*(δ:ℝ) := Real.coe_toNNReal _ (by linarith [hd.2])
  have lt : δ < T := NNReal.coe_lt_coe.mp (by rw [et]; linarith [hd.2])
  have hu : Paths.PredictableField (White.later F r).predictable (after r u) :=
    Unified.Shift.field (τ:=fun _ => r) (isStoppingTime_const F r) sol.paths.predictable
  have ph := pole_pred hu T 0 γ
  have hc := pole_clock sol r T (hp.trans lt) 0
  obtain ⟨I,hi⟩ := jump_exists rb V ph MeasurableSet.univ hc
  obtain ⟨J,hj,jd⟩ := jump_dom hp sf nf ph hc
    (fun t w y => mul_nonneg (heatKernel_nonneg _ _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) hi
  have me₀ : MeasurableSet[(White.later F r) 0] E := by
    rwa [White.later,Unified.Shift.const,add_zero]
  have mx (s) : Measurable[ambient Q] (X s) :=
    (sol.paths.adapted s).mono ((F.le _).trans le) le_rfl
  have rc : (usual (White.later F r) Q).IsRightContinuous := by infer_instance
  refine @H (NullMeasurableSpace Ω Q) _ (completedLaw Q) _ (usual (White.later F r) Q)
    (usual_complete (White.later F r) Q) rc E δ hd (fun s => X (r+s)) J a B.carrierᶜ
    (complete_driver V B) T (pole T 0 γ (after r u))
    (Measurable.mono ph (MeasurableSpace.prod_mono (pred_usual (White.later F r) Q) le_rfl) le_rfl)
    (hq.ae_le hc) hj (original_le (White.later F r) Q 0 _ me₀) (mx _) (mx _) ?_ ?_
  · rw [add_zero]
    apply (ae_restrict_iff' (μ:=completedLaw Q) (le _ (F.le _ _ me))).mpr
    exact hq.ae_le ((ae_restrict_iff' (F.le _ _ me)).mp start)
  intro s hs
  rw [add_zero]
  have hh := smoothed_jump sol r T (hp.trans lt) s (hs.trans_lt lt) rb hi
  rw [et] at hh
  filter_upwards [hq.ae_le hh,jd] with w h1 h2
  exact h1.trans_le (add_le_add le_rfl (h2 s))
#print axioms stable_tail_actual
end SHEUnified.K3.Physical