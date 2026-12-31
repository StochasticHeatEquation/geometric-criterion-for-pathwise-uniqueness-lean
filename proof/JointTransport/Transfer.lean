import JointTransport.Equations
import Actual.FullSolution

/- Transfer on arbitrary original spaces.  The common law retains the entire
marked random measure and its finite-window counts, or the entire white noise.
The target variable takes values in the actual evaluation-measurable path space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Gaussian Couple Local16.Strong
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

universe u v
variable {Ω : Type u} {Δ : Type v} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {b : ℝ → ℝ → ℝ}
    {X : Paths.Process Ω} {u₀ : Paths.Field Ω} {y : Δ → Cad}

theorem path_adapted (hd : Paths.WeakData P F α μ X u₀) :
    Adapted F (track (path μ X)) := by
  intro t A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) ((hd.adapted t) hA)
  filter_upwards [path_agrees hd] with w hw
  simp only [mem_preimage,track,hw]

theorem track_meas (ha : Adapted G (track y)) : Measurable y := by
  have h : Measurable (fun z => (y z).val) :=
    measurable_pi_iff.mpr fun t => (ha t).mono (G.le t) le_rfl
  exact h.subtype_mk (h:=fun z => (y z).property)

theorem factor_law {E : Type} [MeasurableSpace E] {U : Ω → E} {V : Δ → E}
    (hu : Measurable U) (hv : Measurable V) (hd : Paths.WeakData P F α μ X u₀)
    (ha : Adapted G (track y))
    (hl : P.map (fun w => (path μ X w,U w)) = Q.map (fun z => (y z,V z))) :
    ∃ (B : Type) (_ : MeasurableSpace B) (R : Measure B) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace B)) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (p : Ω → B) (q : Δ → B) (x : B → Cad) (Z : B → E),
      MeasurePreserving p P R ∧ MeasurePreserving q Q R ∧
      (∀ t, @Measurable Ω B (F t) (H t) p) ∧ (∀ t, @Measurable Δ B (G t) (H t) q) ∧
      Measurable x ∧ Adapted H (track x) ∧ (∀ᵐ w ∂P, ∀ t, (x (p w)).val t = X t w) ∧
      x ∘ q = y ∧ Measurable Z ∧ (∀ w, Z (p w) = U w) ∧ (∀ z, Z (q z) = V z) ∧
      (∀ {A : Type} [e : MeasurableSpace A] (f : E → A) (t : ℝ≥0), Measurable f →
        Measurable[F t] (f ∘ U) → Measurable[G t] (f ∘ V) → Measurable[H t] (f ∘ Z)) := by
  let l (w : Ω) := (path μ X w,U w)
  let r (z : Δ) := (y z,V z)
  let L := P.map l
  have ml : Measurable l := (path_meas hd).prodMk hu
  have mr : Measurable r := (track_meas ha).prodMk hv
  haveI : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff ml.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure P))
  haveI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  haveI : Q.IsComplete := Filtration.IsComplete.isComplete_measure G
  let B := NullMeasurableSpace (Cad × E) L
  let p : Ω → B := l
  let q : Δ → B := r
  let H := common F G p q
  let x : B → Cad := fun z => z.1
  let Z : B → E := fun z => z.2
  have hp := completeMap (show MeasurePreserving l P L from
    ⟨ml,rfl⟩)
  have hq := completeMap (show MeasurePreserving r Q L from
    ⟨mr,hl.symm⟩)
  have hx : Measurable x := (measurable_fst.nullMeasurable (μ:=L)).measurable'
  have hZ : Measurable Z := (measurable_snd.nullMeasurable (μ:=L)).measurable'
  have hxa : Adapted H (track x) := fun t =>
    common_meas ((measurable_pi_apply t).comp (measurable_subtypeVal.comp hx))
      (path_adapted hd t) (ha t)
  have hR : IsProbabilityMeasure L.completion := ⟨measure_univ (μ:=L)⟩
  refine ⟨B,inferInstance,L.completion,hR,H,common_complete hp hq,inferInstance,p,q,x,Z,
    hp,hq,common_left,common_right,hx,hxa,path_agrees hd,rfl,hZ,fun _ => rfl,fun _ => rfl,?_⟩
  intro A e f t hf hl' hr'
  exact common_meas (hf.comp hZ) hl' hr'

variable {W : WhiteNoise P F} {V : WhiteNoise Q G} {D : MarkedPRM a P F}
    {J : MarkedPRM a Q G}

set_option maxHeartbeats 1500000 in
theorem transfer_white_weak (h : WhiteWeak W b μ X u₀) (hb : Measurable (Function.uncurry b))
    (ha : Adapted G (track y))
    (hl : P.map (fun w => (path μ X w,whiteSignal W w)) =
      Q.map (fun z => (y z,whiteSignal V z))) :
    WhiteWeak V b μ (track y) (leftDensity (track y)) := by
  obtain ⟨B,c,R,hR,H,hc,hr,p,q,x,Z,hp,hq,hp',hq',hx,had,he,hy,hZ,hU,hV,hpast⟩ :=
    factor_law (white_meas W) (white_meas V) h.paths ha hl
  let L : WhiteNoise R H := imageWhite W hp hp' Z hZ hU
    (fun t A ht => hpast (fun e => e A) t (measurable_pi_apply A) (W.past t A ht)
      (V.past t A ht))
  have ht := h.descend (V:=L) hb hp hp' (fun A => ae_of_all _ fun w =>
    congrFun (hU w) A) hx had he
  have hy' : WhiteWeak V b μ (track (x ∘ q)) (leftDensity (track (x ∘ q))) :=
    ht.pull hq hq' (fun A => ae_of_all _ fun z => congrFun (hV z) A)
  rwa [hy] at hy'

set_option maxHeartbeats 1500000 in
theorem transfer_mark_weak (h : MarkWeak D b μ X u₀) (hb : Measurable (Function.uncurry b))
    (ha : Adapted G (track y))
    (hl : P.map (fun w => (path μ X w,markSignal D w)) =
      Q.map (fun z => (y z,markSignal J z))) :
    MarkWeak J b μ (track y) (leftDensity (track y)) := by
  obtain ⟨B,c,R,hR,H,hc,hr,p,q,x,Z,hp,hq,hp',hq',hx,had,he,hy,hZ,hU,hV,hpast⟩ :=
    factor_law (mark_meas D) (mark_meas J) h.paths ha hl
  let L : MarkedPRM a R H := imageMark D hp hp' Z hZ hU
    (fun t A ht => hpast (fun e => e.2 A) t ((measurable_pi_apply A).comp measurable_snd)
      (D.past t A ht) (J.past t A ht))
  have ht := h.descend (J:=L) hb hp hp' (fun A => ae_of_all _ fun w =>
    congrArg (fun s : MarkSignal a => s.2 A) (hU w)) hx had he
  have hy' : MarkWeak J b μ (track (x ∘ q)) (leftDensity (track (x ∘ q))) :=
    ht.pull hq hq' (fun A => ae_of_all _ fun z =>
      congrArg (fun s : MarkSignal a => s.2 A) (hV z))
  rwa [hy] at hy'

theorem transfer_joint_solution_white (h : Gaussian.Solution W γ μ X u₀)
    (ha : Adapted G (track y))
    (hl : P.map (fun w => (path μ X w,whiteSignal W w)) =
      Q.map (fun z => (y z,whiteSignal V z))) :
    Gaussian.Solution V γ μ (track y) (leftDensity (track y)) := by
  have hw : WhiteWeak W (powerCoeff γ) μ X u₀ :=
    ⟨h.paths.weakData,(white_power.mp h).2.2.equation⟩
  have hh := transfer_white_weak hw
    (show Measurable (Function.uncurry (powerCoeff γ)) from measurable_snd.pow_const γ) ha hl
  apply (SHEClosed.Actual.Regularity.gaussian_iff h.nonzero).mpr
  refine ⟨h.admissible,hh.paths,fun f hf => ?_⟩
  obtain ⟨_,hl',he⟩ := hh.equation f hf
  exact ⟨he.exists.choose_spec.1,hl',he.mono fun _ hw' => hw'.2⟩

theorem transfer_joint_solution_mark (h : Stable.LocalSolution D γ μ X u₀)
    (ha : Adapted G (track y))
    (hl : P.map (fun w => (path μ X w,markSignal D w)) =
      Q.map (fun z => (y z,markSignal J z))) :
    Stable.LocalSolution J γ μ (track y) (leftDensity (track y)) := by
  have hw : MarkWeak D (powerCoeff γ) μ X u₀ :=
    ⟨h.paths.weakData,(jump_power.mp h).2.2.equation⟩
  have hh := transfer_mark_weak hw
    (show Measurable (Function.uncurry (powerCoeff γ)) from measurable_snd.pow_const γ) ha hl
  apply (SHEClosed.Actual.Regularity.stable_iff h.nonzero).mpr
  refine ⟨h.admissible,hh.paths,fun f hf => ?_⟩
  obtain ⟨I,hI,he⟩ := hh.equation f hf
  exact ⟨he.exists.choose_spec.1,I,hI,he.mono fun _ hw' => hw'.2⟩

end Unified.JointTransport

#check @Unified.JointTransport.path_adapted
#print axioms Unified.JointTransport.path_adapted
#check @Unified.JointTransport.track_meas
#print axioms Unified.JointTransport.track_meas
#check @Unified.JointTransport.factor_law
#print axioms Unified.JointTransport.factor_law
#check @Unified.JointTransport.transfer_white_weak
#print axioms Unified.JointTransport.transfer_white_weak
#check @Unified.JointTransport.transfer_mark_weak
#print axioms Unified.JointTransport.transfer_mark_weak
#check @Unified.JointTransport.transfer_joint_solution_white
#print axioms Unified.JointTransport.transfer_joint_solution_white
#check @Unified.JointTransport.transfer_joint_solution_mark
#print axioms Unified.JointTransport.transfer_joint_solution_mark
