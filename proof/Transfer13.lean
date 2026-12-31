import Mean13
import Version13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]

theorem active_ae (path : Unified.Paths.PathData μ F α ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a j T o)
    (ha : 0 < a) (hj : 0 ≤ j) (i : ℕ) {Q : Ω × ℝ → Prop}
    (h : ∀ᵐ z ∂stopped μ (shapeStop X u a j (i+1) T T), Q z) :
    ∀ᵐ z ∂ST μ D.T, z.1 < stop D i z.2 → Q z.swap := by
  have hs := shapeStop_time path ha j (i+1) T T
  rw [stopped] at h
  have e := (ae_restrict_iff' (cut_measurable hs)).mp h
  have h' := e.filter_mono (ae_mono (Measure.prod_mono le_rfl
    (Measure.restrict_mono_set volume (show Ioc 0 D.T ⊆ Ioi 0 from Ioc_subset_Ioi_self))))
  have g : ∀ᵐ z ∂ST μ D.T, (z.1.toNNReal : WithTop ℝ≥0) ≤
      shapeStop X u a j (i+1) T T z.2 → Q z.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h'
  have ht : ∀ᵐ z ∂ST μ D.T, z.1 ∈ Ioc 0 D.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [g,ht,Measure.quasiMeasurePreserving_snd.ae law] with z hz ht ho
  intro act
  apply hz
  rw [stop_eq z.2 (realize ho ha hj).1 path.predictable hj i T,WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe]
  exact le_min (ht.2.trans_eq ho.horizon) act.le

theorem Mean.transfer {i : ℕ} {Y G Y' G' : ℝ → Ω → ℝ} (mean : Mean μ D i Y G)
    (y : ∀ᵐ o ∂μ, ∀ t, Y t o = Y' t o)
    (g : ∀ᵐ z ∂ST μ D.T, z.1 < stop D i z.2 → G z.1 z.2 = G' z.1 z.2) :
    Mean μ D i Y' G' := by
  have ge : Function.uncurry (gate (stop D i) G) =ᵐ[ST μ D.T]
      Function.uncurry (gate (stop D i) G') := by
    filter_upwards [g] with z hz
    by_cases h : z.1 < stop D i z.2
    · simp only [Function.uncurry,gate,h,ite_true,hz h]
    simp only [Function.uncurry,gate,h,ite_false]
  have init : Y 0 =ᵐ[μ] Y' 0 := y.mono fun o ho => ho 0
  have term (t : ℝ) : (fun o => Y (min t (stop D i o)) o) =ᵐ[μ]
      fun o => Y' (min t (stop D i o)) o := y.mono fun o ho => ho _
  refine ⟨mean.init.congr init,fun t ht => (mean.term t ht).congr (term t),
    mean.int.congr ge,?_⟩
  intro t ht
  rw [← integral_congr_ae (term t),← integral_congr_ae init,mean.eq t ht]
  apply integral_congr_ae
  have hs : ∀ᵐ o ∂μ, ∀ᵐ s ∂clockVol D.T, gate (stop D i) G s o = gate (stop D i) G' s o :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ge)
  filter_upwards [hs] with o ho
  rw [← gated_primitive,← gated_primitive]
  exact integral_congr_ae (ho.filter_mono (ae_mono (Measure.restrict_mono_set volume
    (Ioc_subset_Ioc_right ht.2))))

theorem transport (P : Gen.Par) {A : Suite}
    (path : Unified.Paths.PathData μ F α ν X u)
    (law : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (ha : 0 < a) (hj : 0 ≤ j) (i : ℕ) (x h : ℝ) (V : FiniteMeasure ℝ → ℝ)
    (G : Ω × ℝ → ℝ)
    (e : Mean μ D i (fun t o => V (X t.toNNReal o)) (fun s o => G (o,s)))
    (val : ∀ m : FiniteMeasure ℝ, let z := P.stateAt m (posH a h) x (posH_pos ha h)
      V m = P.test A z.z z.n)
    (eq : ∀ᵐ z ∂stopped μ (shapeStop X u a j (i+1) T T),
      G z = P.Ls A (field u z.swap) x (posH a h))
    (pos : ∀ᵐ z ∂ST μ D.T, z.1 < stop D i z.2 → 0 < ((win P D ha).now (z,x,h)).z) :
    Mean μ D i (rawTest P D ha A x h)
      (fun s o => generator P D ha A (field u) ((s,o),x,h)) := by
  refine e.transfer ?_ ?_
  · filter_upwards [law] with o ho
    intro t
    unfold rawTest
    rw [ho.1 t]
    exact val _
  · filter_upwards [active_ae path (law.mono fun _ h => h.2) ha hj i eq,pos] with z hz hp
    intro act
    unfold generator
    rw [ite_eq_right (hp act).ne']
    exact hz act
