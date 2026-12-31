import DS5Source
import Actual.PoissonSource
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Move the marked cloud to the counting space itself. The outcome is a
    measure and the random measure is the identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal
namespace DS5.Config
set_option maxHeartbeats 2000000

abbrev Input := Measure Point
variable {a : Index}

def count (A : Window a) (N : Input) : ℕ := hit_embedding.invFun (N A.carrier)
theorem measurable_count (A : Window a) : Measurable (count A) :=
  hit_embedding.measurable_invFun.comp (Measure.measurable_coe A.measurable)
def raw (a : Index) : Filtration ℝ≥0 (inferInstance : MeasurableSpace Input) where
  seq t := ⨆ j : PastWindows a t, MeasurableSpace.comap (count j.val) inferInstance
  mono' := by
    intro s t h
    apply iSup_le
    intro j
    exact le_iSup (fun i : PastWindows a t => MeasurableSpace.comap (count i.val) inferInstance)
      ⟨j.val, fun p hp => (j.property p hp).trans h⟩
  le' _ := iSup_le fun i => (measurable_count i.val).comap_le

variable (a : Index)
def law : Measure Input := (cloudLaw a).map rain

theorem raw_meas (t : ℝ≥0) : Measurable[history a t,raw a t] rain := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap rain
    (⨆ j : PastWindows a t, MeasurableSpace.comap (count j.val) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  exact (tally_at (fun i : PastWindows a t => i.val) j).comap_le

theorem later_meas (t : ℝ≥0) :
    Measurable[futureCounts (uncompletedSource a).count t,futureCounts (@count a) t] rain := by
  rw [measurable_iff_comap_le,futureCounts,MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup (fun i : {A : Window a // ∀ p ∈ A.carrier, t < p.1} =>
    MeasurableSpace.comap ((uncompletedSource a).count i.val) inferInstance) j

theorem rain_borel : Measurable rain := Measure.measurable_of_measurable_coe _ rain_meas

instance prob : IsProbabilityMeasure (law a) := ⟨by
  rw [law,Measure.map_apply rain_borel MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem push_law (A : Window a) :
    (law a).map (count A) = poissonMeasure (intensity a A.carrier).toNNReal := by
  rw [law,Measure.map_map (measurable_count A) rain_borel]
  exact (uncompletedSource a).law A

theorem disjoint (n : ℕ) (A : Fin n → Window a)
    (ha : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => count (A i)) (law a) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_count (A i)).aemeasurable)]
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (tally_meas (A i)).aemeasurable)).mp ((uncompletedSource a).disjoint n A ha)
  rw [law,Measure.map_map (show Measurable (fun ω i => count (A i) ω)
    from Measurable.of_eval fun i => measurable_count (A i)) rain_borel]
  refine h.trans ?_
  congr 1
  funext i
  rw [Measure.map_map (measurable_count (A i)) rain_borel]
  rfl

theorem future (t : ℝ≥0) : Indep (raw a t) (futureCounts (@count a) t) (law a) := by
  have hle : futureCounts (@count a) t ≤ (inferInstance : MeasurableSpace Input) :=
    iSup_le fun i => (measurable_count i.val).comap_le
  rw [Indep_iff]
  intro A B ha hb
  rw [law,Measure.map_apply rain_borel (((raw a).le t _ ha).inter (hle _ hb)),
    Measure.map_apply rain_borel ((raw a).le t _ ha),Measure.map_apply rain_borel (hle _ hb)]
  exact (Indep_iff _ _ _).mp ((uncompletedSource a).future t) _ _ (raw_meas a t ha) (later_meas a t hb)

def rawDriver : MarkedPRM a (law a) (raw a) where
  N := id
  eval _ h := Measure.measurable_coe h
  count := count
  measurable := measurable_count
  version A := by
    have h := measurableSet_eq_fun (Measure.measurable_coe A.measurable)
      (show Measurable (fun N => (count A N : ℝ≥0∞)) from
        (measurable_of_countable _).comp (measurable_count A))
    change ∀ᵐ x ∂law a, x A.carrier = (count A x : ℝ≥0∞)
    rw [law,ae_map_iff rain_borel.aemeasurable h]
    exact (uncompletedSource a).version A
  law := push_law a
  disjoint := disjoint a
  past t A h := Measurable.of_comap_le (le_iSup
    (fun j : PastWindows a t => MeasurableSpace.comap (count j.val) inferInstance) ⟨A,h⟩)
  future := future a

abbrev Sample := NullMeasurableSpace Input (law a)
abbrev probLaw : Measure (Sample a) := (law a).completion
def N (x : Sample a) : Input := x
instance completed_prob : IsProbabilityMeasure (probLaw a) :=
  ⟨measure_univ (μ:=law a)⟩
theorem N_meas : Measurable (N a) :=
  (measurable_id.nullMeasurable (μ:=law a)).measurable'
theorem N_preserving : MeasurePreserving (N a) (probLaw a) (law a) := by
  refine ⟨N_meas a,?_⟩
  ext s hs
  rw [Measure.map_apply (N_meas a) hs]
  rfl

def past : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample a)) where
  seq t := ((raw a) t).comap (N a)
  mono' _ _ h := MeasurableSpace.comap_mono ((raw a).mono h)
  le' t := (MeasurableSpace.comap_mono ((raw a).le t)).trans (N_meas a).comap_le

theorem past_indep (t : ℝ≥0) :
    Indep (past a t) ((futureCounts (rawDriver a).count t).comap (N a)) (probLaw a) := by
  rw [Indep_iff]
  rintro _ _ ⟨s,hs,rfl⟩ ⟨u,hu,rfl⟩
  exact (Indep_iff _ _ _).mp ((rawDriver a).future t) s u hs hu

abbrev F := usual (probLaw a) (past a)
def driver : MarkedPRM a (probLaw a) (F a) :=
  pull_driver (rawDriver a) (N_preserving a)
    (le_usual (P:=probLaw a) (past a))
    (right_future (rawDriver a) (N_preserving a) (past_indep a))
theorem same (ω : Sample a) : (driver a).N ω = N a ω := rfl

#print axioms rawDriver
#print axioms N_preserving
#print axioms past_indep
#print axioms driver
#print axioms same
end DS5.Config
