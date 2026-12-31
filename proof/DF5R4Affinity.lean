import DF5R4Delay
import DF5R3Readings

/-! A single real reading may be unbounded. Conditional integrability
and its mean are transferred to every restart satisfying the countable law. -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
local instance : PolishSpace (FiniteMeasure ℝ) := Stamp.state_polish
open CriticalGeometry

universe w
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {h l : ℝ}

theorem rational_read (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v)
    (s t : ℝ≥0) {f : StatePair → ℝ} (mf : Measurable f)
    (int : Integrable (f ∘ stateAt X Y (s+t)) P) :
    ∀ᵐ ω ∂P, ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsComplete Q] [G.IsRightContinuous]
      {X' Y' : Paths.Process S} {u' v' : Paths.Field S},
      Paths.WeakData Q G α (X s ω) X' u' → Paths.WeakData Q G α (Y s ω) Y' v' →
      (∀ q : ℚ, 0 < q → Q.map (stateAt X' Y' (qtime q)) = lawAfter P F s X Y (qtime q) ω) →
      Integrable (f ∘ stateAt X' Y' t) Q ∧
      P[f ∘ stateAt X Y (s+t) | F s] ω = ∫ z, f (stateAt X' Y' t z) ∂Q := by
  have hm := Mark.see_meas (F.le s)
  have hz : Measurable (stateAt X Y (s+t)) :=
    ((px.adapted _).mono (F.le _) le_rfl).prodMk ((py.adapted _).mono (F.le _) le_rfl)
  have h := condExp_ae_eq_integral_condDistrib hm hz.aemeasurable mf.stronglyMeasurable int
  rw [Mark.view_comap] at h
  have ji : Integrable (fun p : Mark.View (F s) × StatePair => f p.2)
      (P.map (fun z => (Mark.see (F s) z,stateAt X Y (s+t) z))) :=
    (integrable_map_measure (mf.comp measurable_snd).aestronglyMeasurable (hm.prodMk hz).aemeasurable).mpr int
  have hi := ji.condDistrib_ae hm.aemeasurable hz.aemeasurable
  filter_upwards [h,hi,recover_real px py s t] with ω he hi' heq
  intro S mS Q iQ G cg rg X' Y' u' v' px' py' rat
  let Z := pairPaths (X s ω) (Y s ω) X' Y'
  have hZ : Measurable Z := pairs_meas px' py'
  haveI : IsProbabilityMeasure (Q.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr iQ
  have law : Q.map (stateAt X' Y' t) = lawAfter P F s X Y t ω :=
    (laws_ae px' py' _).symm.trans (heq (Q.map Z) inferInstance (fun q hq =>
      (laws_ae px' py' _).trans (rat q hq)))
  have hz' : Measurable (stateAt X' Y' t) :=
    ((px'.adapted _).mono (G.le _) le_rfl).prodMk ((py'.adapted _).mono (G.le _) le_rfl)
  have ix : Integrable f (lawAfter P F s X Y t ω) := hi'
  rw [← law] at ix
  exact ⟨(integrable_map_measure mf.aestronglyMeasurable hz'.aemeasurable).mp ix,
    he.trans ((congrArg (fun N : Measure StatePair => ∫ z, f z ∂N) law.symm).trans
      (integral_map hz'.aemeasurable mf.aestronglyMeasurable))⟩

theorem rational_affinity (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : massInput P μ X) (my : massInput P ν Y)
    (mΦ : Measurable Φ) (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ)
    (hh : 0 < h) (hl : 400*h < l) (k ρ x : ℝ) :
    ∀ᵐ ω ∂P, ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsComplete Q] [G.IsRightContinuous]
      {X' Y' : Paths.Process S} {u' v' : Paths.Field S},
      Paths.WeakData Q G α (X (baseTime l h) ω) X' u' →
      Paths.WeakData Q G α (Y (baseTime l h) ω) Y' v' →
      (∀ q : ℚ, 0 < q → Q.map (stateAt X' Y' (qtime q)) =
        lawAfter P F (baseTime l h) X Y (qtime q) ω) →
      Integrable (future X' Y' Φ k h x) Q ∧
      zoomLoss P F Φ X Y k ρ h (l+2*h) x ω =
        expected (X (baseTime l h) ω) (Y (baseTime l h) ω) Φ k ρ h x
          (∫ z, future X' Y' Φ k h x z ∂Q) := by
  have eq : baseTime l h + (401*h).toNNReal = (l+2*h-h).toNNReal := by
    rw [baseTime,← Real.toNNReal_add (by linarith : 0 ≤ l-400*h) (by positivity : 0 ≤ 401*h)]
    ring_nf
  have a : Measurable (affinityRead Φ k h x) := Real.continuous_sqrt.measurable.comp
    ((zoomApply measurable_fst mΦ h k x).mul (zoomApply measurable_snd mΦ h k x))
  have ia : Integrable (affinityRead Φ k h x ∘ stateAt X Y (baseTime l h + (401*h).toNNReal)) P := by
    rw [eq]
    exact affinity_int px py mx my mΦ dom hh hl k x
  filter_upwards [rational_read px.weakData py.weakData (baseTime l h) (401*h).toNNReal a ia] with ω he
  intro S mS Q iQ G cg rg X' Y' u' v' px' py' rat
  obtain ⟨hi,hv⟩ := he px' py' rat
  refine ⟨hi,?_⟩
  rw [eq] at hv
  unfold future
  change _ = expected _ _ _ _ _ _ _ (∫ z, affinityRead Φ k h x (stateAt X' Y' (401*h).toNNReal z) ∂Q)
  rw [← hv]
  simp only [zoomLoss,defect,expected,affinityRead,atZoom,baseTime,Function.comp_def,stateAt,
    show l+2*h-402*h = l-400*h by ring]

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.rational_read
#print axioms SHEUnified.Group11.Fibre.DF5.rational_read
#check @SHEUnified.Group11.Fibre.DF5.rational_affinity
#print axioms SHEUnified.Group11.Fibre.DF5.rational_affinity
