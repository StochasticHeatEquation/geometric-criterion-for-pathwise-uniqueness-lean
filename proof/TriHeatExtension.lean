import G19DProduct
import G19TriangleIntegral
import Actual.EventFactor
import Actual.ObservedPast
import TriHeatTight
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

/-- Relative convergence keeps every event on the original probability space.
Completion is performed only after disintegration. -/
abbrev Sample (Q : Measure (Ω × Space)) := NullMeasurableSpace (Ω × Space) Q
abbrev prob (Q : Measure (Ω × Space)) : Measure (Sample Q) := Q.completion
def old (Q : Measure (Ω × Space)) (z : Sample Q) : Ω := z.1
def addedPath (Q : Measure (Ω × Space)) (z : Sample Q) : Space := z.2

instance prob_one : IsProbabilityMeasure (prob Q) := ⟨measure_univ (μ:=Q)⟩

omit [IsProbabilityMeasure Q] in
theorem meas_old (Q : Measure (Ω × Space)) : Measurable (old Q) :=
  (measurable_fst.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure Q] in
theorem meas_path (Q : Measure (Ω × Space)) : Measurable (addedPath Q) :=
  (measurable_snd.nullMeasurable (μ:=Q)).measurable'

def rawPast (Q : Measure (Ω × Space)) (F : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample Q)) where
  seq t := (F t).comap (old Q) ⊔ seen (addedPath Q) t
  mono' _ _ ht := sup_le_sup (MeasurableSpace.comap_mono (F.mono ht))
    ((pastFilter (meas_path Q)).mono ht)
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans (meas_old Q).comap_le)
    ((pastFilter (meas_path Q)).le t)

abbrev history (Q : Measure (Ω × Space)) (F : Filtration ℝ≥0 m) :=
  usual (prob Q) (rawPast Q F)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure Q] in
theorem retain (F : Filtration ℝ≥0 m) (hq : Q.map Prod.fst = P) :
    Inclusion.Retains P F (prob Q) (history Q F) (old Q) := by
  refine ⟨⟨meas_old Q,?_⟩,fun t => le_trans le_sup_left (le_usual (P:=prob Q) (rawPast Q F) t)⟩
  ext s hs
  rw [Measure.map_apply (meas_old Q) hs,← hq,Measure.map_apply measurable_fst hs]
  rfl

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure Q] in
theorem new_past (Q : Measure (Ω × Space)) (F : Filtration ℝ≥0 m) :
    pastFilter (meas_path Q) ≤ history Q F :=
  fun t => le_trans le_sup_right (le_usual (P:=prob Q) (rawPast Q F) t)

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem visible {Y : Ω → Space} (hy : ∀ t, seen Y t ≤ F t) (t : ℝ≥0) :
    Measurable[F t] (pastField t ∘ Y) := by
  let : MeasurableSpace Ω := F t
  apply Measurable.of_eval
  rintro ⟨i,c⟩
  by_cases hc : 2 ≤ c.1 ∧ start i c ≤ t
  · simp only [Function.comp_def,pastField,ite_eq_left hc]
    apply Measurable.of_comap_le
    refine le_trans ?_ (hy t)
    refine le_iSup_of_le i (le_iSup_of_le c (le_iSup_of_le hc.1 (le_iSup_of_le hc.2 ?_)))
    exact le_rfl
  simp only [Function.comp_def,pastField,ite_eq_right hc]
  exact measurable_const

omit m in
theorem seen_le {Y : Ω → Space} (t : ℝ≥0) :
    seen Y t ≤ MeasurableSpace.comap (pastField t ∘ Y) inferInstance := by
  let : MeasurableSpace Ω := MeasurableSpace.comap (pastField t ∘ Y) inferInstance
  have hm : Measurable (pastField t ∘ Y) := Measurable.of_comap_le le_rfl
  refine iSup_le fun i => iSup_le fun c => iSup_le fun hc => iSup_le fun hs => ?_
  have hv := (measurable_pi_apply (i,c)).comp hm
  simp only [Function.comp_def,pastField,ite_eq_left (And.intro hc hs)] at hv
  exact hv.comap_le

omit [F.IsRightContinuous] [F.IsComplete P] in
/-- This is independence of the joint future, without disintegrating the noises separately. -/
theorem future {Y : ℕ → Ω → Space} {H : ℝ≥0 → MeasurableSpace Ω}
    (hq : Q.map Prod.fst = P) (hr : Relative P Y Q)
    (hx : ∀ i t, seen (Y i) t ≤ F t) (hf : OpenFuture P H)
    (hi : ∀ t, Indep (F t) (H t) P) (t : ℝ≥0) :
    Indep (history Q F t) ((H t).comap (old Q)) (prob Q) := by
  refine (hf.lift (retain F hq).law).right (F:=rawPast Q F) ?_ t
  intro s
  have hr' := rel_indep (F.le s) (hf.small s) (hi s) hr hq (pastField_cont s)
    (fun i => visible (hx i) s)
  have h0 := indep_of_indep_of_le_left hr'
    (sup_le_sup (le_refl ((F s).comap (Prod.fst : Ω × Space → Ω)))
      (seen_le (Y:=Prod.snd) s))
  rw [Indep_iff] at h0 ⊢
  exact h0

abbrev RecordSpace := (Space × Space) × (ArrayR × ArrayR)

def beforeLaw (u : Paths.Field Ω) (V : ℕ → Paths.Field Ω)
    (A B : Ω → ArrayR) (i : ℕ) (ω : Ω) : RecordSpace :=
  ((path u ω,path (V i) ω),A ω,B ω)

def afterLaw (Q : Measure (Ω × Space)) (u : Paths.Field Ω)
    (A B : Ω → ArrayR) (z : Sample Q) : RecordSpace :=
  ((path u (old Q z),addedPath Q z),A (old Q z),B (old Q z))

def difference (Q : Measure (Ω × Space)) := display (addedPath Q)

variable {A B : Ω → ArrayR} {φ : ℕ → ℕ}

structure Joint (P : Measure Ω) [IsProbabilityMeasure P] (u : Paths.Field Ω)
    (V : ℕ → Paths.Field Ω) (A B : Ω → ArrayR) (Q : Measure (Ω × Space))
    [IsProbabilityMeasure Q] (φ : ℕ → ℕ) : Prop where
  strict : StrictMono φ
  old_law : Q.map Prod.fst = P
  relative : Relative P (fun i => path (V (φ i))) Q
  law : TendstoInDistribution (beforeLaw u V A B ∘ φ) atTop (afterLaw Q u A B)
    (fun _ => P) (prob Q)

theorem extract (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (ha : Measurable A) (hb : Measurable B) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Space)) (_ : IsProbabilityMeasure Q),
      Joint P u V A B Q φ := by
  have c := tight_from_lower s q
  have hm := path_meas (Group02.RegDensity.pred s) (Group02.RegDensity.represented s)
  have : Nonempty Space := (nonempty_of_isProbabilityMeasure P).map (path u)
  let E := (ℕ → Space) × (Space × ArrayR × ArrayR)
  let G : Ω → E := fun ω => (fun i => path (V i) ω,path u ω,A ω,B ω)
  have hg : Measurable G := (Measurable.of_eval c.measurable).prodMk (hm.prodMk (ha.prodMk hb))
  let x : ℕ → E → Space := fun i e => e.1 i
  have hx (i) : Measurable (x i) := (measurable_pi_apply i).comp measurable_fst
  obtain ⟨φ,Q,hQ,hφ,hq,hr,hl⟩ := relative_subseq (P:=P) hg hx c.tight
  let f : E × Space → RecordSpace := fun e => ((e.1.2.1,e.2),e.1.2.2)
  have hf : Continuous f := (continuous_fst.snd.fst.prodMk continuous_snd).prodMk continuous_fst.snd.snd
  have hlim := hl.continuous_comp hf
  have hme : Measurable (afterLaw Q u A B) :=
    ((hm.comp (meas_old Q)).prodMk (meas_path Q)).prodMk ((ha.prodMk hb).comp (meas_old Q))
  refine ⟨φ,Q,hQ,hφ,hq,hr,hlim.forall_aemeasurable,hme.aemeasurable,?_⟩
  have he : ((prob Q).map (afterLaw Q u A B)).toProbabilityMeasure =
      (Q.map (f ∘ fun z => (G z.1,z.2))).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    ext S hS
    change (prob Q).map (afterLaw Q u A B) S = Q.map _ S
    have hf' : Measurable (f ∘ fun z : Ω × Space => (G z.1,z.2)) :=
      hf.measurable.comp ((hg.comp measurable_fst).prodMk measurable_snd)
    rw [Measure.map_apply hme hS,Measure.map_apply hf' hS]
    rfl
  rw [he]
  exact hlim.tendsto

end SHEUnified.TriHeat
end
