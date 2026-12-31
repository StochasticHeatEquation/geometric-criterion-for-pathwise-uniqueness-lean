import Actual.FutureWindows
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F)
  {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {Y : Λ → Ω}
variable [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l}

theorem lift_disjoint (hy : MeasurePreserving Y Q P) (n : ℕ) (A : Fin n → Window δ)
    (ha : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => D.count (A i) ∘ Y) Q := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (D.measurable (A i)).aemeasurable)).mp (D.disjoint n A ha)
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((D.measurable (A i)).comp hy.measurable).aemeasurable)]
  change Q.map ((fun ω i => D.count (A i) ω) ∘ Y) = _
  rw [← Measure.map_map (show Measurable (fun ω i => D.count (A i) ω) from Measurable.of_eval fun i => D.measurable (A i))
    hy.measurable,hy.map_eq,h]
  congr 1
  funext i
  rw [← Measure.map_map (D.measurable (A i)) hy.measurable,hy.map_eq]

/-- The same marked random measure, transported along an outcome projection.
The original past is embedded and all future counts are protected. -/
def pull_driver (hy : MeasurePreserving Y Q P) (hp : ∀ t, (F t).comap Y ≤ J t)
    (hi : ∀ t, Indep (J t) (futureCounts (fun A => D.count A ∘ Y) t) Q) :
    MarkedPRM δ Q J where
  N := D.N ∘ Y
  eval B hb := (D.eval B hb).comp hy.measurable
  count A := D.count A ∘ Y
  measurable A := (D.measurable A).comp hy.measurable
  version A := hy.quasiMeasurePreserving.ae (D.version A)
  law A := by rw [← Measure.map_map (D.measurable A) hy.measurable,hy.map_eq,D.law]
  disjoint := lift_disjoint D hy
  past t A ha := (D.past t A ha).comp (Measurable.of_comap_le (hp t))
  future := hi

theorem right_future [Q.IsComplete] (hy : MeasurePreserving Y Q P)
    (hi : ∀ t, Indep (J t) ((futureCounts D.count t).comap Y) Q) (t : ℝ≥0) :
    Indep (usual Q J t) (futureCounts (fun A => D.count A ∘ Y) t) Q := by
  let G := usual Q J t
  let : MeasurableSpace Λ := l
  let H := fun s : Ioi t => (futureCounts D.count s).comap Y
  have hl (s : Ioi t) : G ≤ aug Q (J s) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s.val (iInf_le_of_le s.property le_rfl)
  have hm : Antitone H := fun _ _ h => MeasurableSpace.comap_mono (future_anti D h)
  have hf (s : Ioi t) : Indep (H s) G Q :=
    indep_of_indep_of_le (aug_indep (hi s)).symm (le_aug Q _) (hl s)
  have hb (s : Ioi t) : H s ≤ l :=
    (MeasurableSpace.comap_mono (future_le D s)).trans hy.measurable.comap_le
  have he := indep_iSup_of_antitone hf hb ((usual Q J).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug Q G) (no_buffer D hy t)

end SHEClosed.Actual.Tight
