import JointTransport.Paths
import Unified.BridgeDomain

/- Exactly the weak path requirements of conditional-path-dirac. No fixed-time
continuous density, support interval or nonzero-start hypothesis is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.JointTransport
open Stable Gaussian Couple Local16.Strong
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω B : Type*} [m : MeasurableSpace Ω] [c : MeasurableSpace B]
    {P : Measure Ω} {R : Measure B} {F : Filtration ℝ≥0 m} {H : Filtration ℝ≥0 c}
    {p : Ω → B} {x : B → Cad} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Y : Paths.Process B} {v : Paths.Field B}
    {α : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {b : ℝ → ℝ → ℝ}

theorem weak_pull [IsProbabilityMeasure P] (hp : MeasurePreserving p P R)
    (ha : ∀ t, @Measurable Ω B (F t) (H t) p) (hy : Paths.WeakData R H α μ Y v) :
    Paths.WeakData P F α μ (fun t w => Y t (p w)) (fun t w => v t (p w)) where
  adapted t := (hy.adapted t).comp (ha t)
  initial := hp.quasiMeasurePreserving.ae hy.initial
  cadlag := hp.quasiMeasurePreserving.ae hy.cadlag
  gaussian h := hp.quasiMeasurePreserving.ae (hy.gaussian h)
  predictable := Measurable.comp hy.predictable (pred_prod_lift ha)
  leftDensity := (hp.prod (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ))))).quasiMeasurePreserving.ae
    hy.leftDensity

theorem pred_marks (hb : Measurable (Function.uncurry b))
    (hu : Paths.PredictableField F.predictable u) {f : ℝ → ℝ} (hf : Measurable f) :
    MarkedPredictable F (markTest b u f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hh : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => testField b u f z.1.1 z.1.2 z.2) :=
    field_pred hb hu hf
  have hx : Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1) :=
    measurable_fst.comp measurable_snd
  exact (hh.comp (measurable_fst.prodMk hx)).mul
    ((measurable_snd.comp measurable_snd).max measurable_const)

theorem eq_marks {u' : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable u') (he : SameSections P u u')
    (hb : Measurable (Function.uncurry b)) {f : ℝ → ℝ} (hf : Measurable f) :
    markTest b u f =ᵐ[P.prod (intensity a)] markTest b u' f := by
  have h₁ := pred_marks hb hu hf
  have h₂ := pred_marks hb hv hf
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h₁.measurable h₂.measurable)).mpr
  filter_upwards [he] with w hw
  have e₁ := h₁.measurable.comp (measurable_prodMk_left (x:=w))
  have e₂ := h₂.measurable.comp (measurable_prodMk_left (x:=w))
  unfold intensity
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun e₁ e₂)).mpr
  filter_upwards [time_preserving.quasiMeasurePreserving.ae hw] with s hs
  have es : ∀ᵐ y ∂(volume : Measure ℝ), u s w y = u' s w y := by simpa using hs
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae es] with z hz
  change markTest b u f (w,s,z) = markTest b u' f (w,s,z)
  change u s w z.1 = u' s w z.1 at hz
  simp only [markTest,testField,hz]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

structure WhiteWeak (W : WhiteNoise P F) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : Paths.WeakData P F 2 μ X u
  equation : ∀ f, IsTest f → ∃ (h : PredictableField F (testField b u f))
      (hl : LocallySquareIntegrable P (testField b u f)),
    Shift.Dynamics P (fun _ => μ) X f (fun t w => Real.sqrt 2 * localIntegral W h hl t w)

structure MarkWeak (D : MarkedPRM a P F) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : Paths.WeakData P F a.val μ X u
  equation : ∀ f, IsTest f → ∃ I, Compensated D (markTest b u f) I ∧
    Shift.Dynamics P (fun _ => μ) X f I

variable [IsProbabilityMeasure R] [H.IsComplete R] [H.IsRightContinuous]
    {W : WhiteNoise P F} {V : WhiteNoise R H} {D : MarkedPRM a P F} {J : MarkedPRM a R H}

theorem WhiteWeak.pull (hy : WhiteWeak V b μ Y v) (hp : MeasurePreserving p P R)
    (ha : ∀ t, @Measurable Ω B (F t) (H t) p)
    (hn : ∀ A, (fun w => V.value A (p w)) =ᵐ[P] W.value A) :
    WhiteWeak W b μ (fun t w => Y t (p w)) (fun t w => v t (p w)) := by
  refine ⟨weak_pull hp ha hy.paths,fun f hf => ?_⟩
  obtain ⟨h,hl,hD⟩ := hy.equation f hf
  exact ⟨white_pred ha h,dynamic_pull hp ha hn h hl hD (white_pred ha h) rfl⟩

theorem MarkWeak.pull (hy : MarkWeak J b μ Y v) (hp : MeasurePreserving p P R)
    (ha : ∀ t, @Measurable Ω B (F t) (H t) p)
    (hn : ∀ A, (fun w => J.count A (p w)) =ᵐ[P] D.count A) :
    MarkWeak D b μ (fun t w => Y t (p w)) (fun t w => v t (p w)) := by
  refine ⟨weak_pull hp ha hy.paths,fun f hf => ?_⟩
  obtain ⟨I,hI,hD⟩ := hy.equation f hf
  exact ⟨fun t w => I t (p w),compensated_lift hp ha hn hI,hp.quasiMeasurePreserving.ae hD⟩

set_option maxHeartbeats 1200000 in
theorem WhiteWeak.descend (h : WhiteWeak W b μ X u) (hb : Measurable (Function.uncurry b))
    (hp : MeasurePreserving p P R) (ha : ∀ t, @Measurable Ω B (F t) (H t) p)
    (hn : ∀ A, (fun w => V.value A (p w)) =ᵐ[P] W.value A)
    (hx : Measurable x) (had : Adapted H (track x))
    (he : ∀ᵐ w ∂P, ∀ t, (x (p w)).val t = X t w) :
    WhiteWeak V b μ (track x) (leftDensity (track x)) := by
  have hd := descend_data hp hx had h.paths he
  have hs := sections_of_data hp hd h.paths he
  refine ⟨hd,fun f hf => ?_⟩
  obtain ⟨hk,hl,hD⟩ := h.equation f hf
  let A := testField b (leftDensity (track x)) f
  have hA : PredictableField H A := field_pred hb hd.predictable hf.1.continuous.measurable
  have eq : EqualField P (testField b u f) (fun t w => A t (p w)) := by
    filter_upwards [hs] with w hw
    filter_upwards [hw] with s hs'
    filter_upwards [hs'] with y hy
    simp only [A,testField,hy]
  have hl' : LocallySquareIntegrable R A := by
    intro t
    refine reflect_ae hp (A:=fun z => pathEnergy A t z ≠ ∞)
      (((hA.measurable_pathEnergy t).mono (H.le t) le_rfl) (measurableSet_singleton ∞)).compl ?_
    filter_upwards [hl t,eq.energy] with w hw he'
    change pathEnergy (fun t w => A t (p w)) t w ≠ ∞
    rw [← he' t]
    exact hw
  have hi := walsh_lift hp ha hn hA hl'
  have hi' := walsh_same_field W hk (white_pred ha hA) hl (white_local hp hl') eq
  have sp := localIntegral_spec V hA hl'
  refine ⟨hA,hl',descend_dynamics hp hx hf
    (fun t => measurable_const.mul (((sp.2.2.1 t).measurable).mono (H.le t) le_rfl))
    (fun z => (continuous_const.mul (sp.1.1 z)).isCadlag.isRightContinuous) he ?_ hD⟩
  filter_upwards [hi,hi'] with w hw hw' t
  exact congrArg (Real.sqrt 2 * ·) ((hw' t).trans (hw t).symm)

set_option maxHeartbeats 1200000 in
theorem MarkWeak.descend (h : MarkWeak D b μ X u) (hb : Measurable (Function.uncurry b))
    (hp : MeasurePreserving p P R) (ha : ∀ t, @Measurable Ω B (F t) (H t) p)
    (hn : ∀ A, (fun w => J.count A (p w)) =ᵐ[P] D.count A)
    (hx : Measurable x) (had : Adapted H (track x))
    (he : ∀ᵐ w ∂P, ∀ t, (x (p w)).val t = X t w) :
    MarkWeak J b μ (track x) (leftDensity (track x)) := by
  have hd := descend_data hp hx had h.paths he
  have hs := sections_of_data hp hd h.paths he
  refine ⟨hd,fun f hf => ?_⟩
  obtain ⟨I,hI,hD⟩ := h.equation f hf
  let A := markTest b (leftDensity (track x)) f
  have hA : MarkedPredictable H A := pred_marks hb hd.predictable hf.1.continuous.measurable
  have hp' : Paths.PredictableField F.predictable (fun t w => leftDensity (track x) t (p w)) :=
    (weak_pull hp ha hd).predictable
  have hi : Compensated D (fun z => A (p z.1,z.2)) I :=
    hI.congr_field (marked_pred_lift ha hA)
      (eq_marks h.paths.predictable hp' hs hb hf.1.continuous.measurable)
  have hl : LocalCost a R A := by
    intro t
    refine reflect_ae hp (A:=fun z => spent a A z t < ∞)
      (measurableSet_lt ((spent_adapted hA a t).mono (H.le t) le_rfl) measurable_const) ?_
    exact hi.localCost t
  obtain ⟨L,hL,hadL,_,hcL⟩ := (J.exists_compensated_iff hA).mpr hl
  exact ⟨L,hL,descend_dynamics hp hx hf (fun t => (hadL t).mono (H.le t) le_rfl)
    (fun z => (hcL z).isRightContinuous) he (hi.unique (compensated_lift hp ha hn hL)) hD⟩

end Unified.JointTransport

#check @Unified.JointTransport.weak_pull
#print axioms Unified.JointTransport.weak_pull
#check @Unified.JointTransport.pred_marks
#print axioms Unified.JointTransport.pred_marks
#check @Unified.JointTransport.eq_marks
#print axioms Unified.JointTransport.eq_marks
#check @Unified.JointTransport.WhiteWeak.pull
#print axioms Unified.JointTransport.WhiteWeak.pull
#check @Unified.JointTransport.MarkWeak.pull
#print axioms Unified.JointTransport.MarkWeak.pull
#check @Unified.JointTransport.WhiteWeak.descend
#print axioms Unified.JointTransport.WhiteWeak.descend
#check @Unified.JointTransport.MarkWeak.descend
#print axioms Unified.JointTransport.MarkWeak.descend
