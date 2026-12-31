import TriHeatDriver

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

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {φ : ℕ → ℕ}
variable {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [PolishSpace Ξ] [BorelSpace Ξ]
    {X : Ω → Ξ} {Y : Sample Q → Ξ}

def FullLaw (P : Measure Ω) [IsProbabilityMeasure P] (u : Paths.Field Ω)
    (V : ℕ → Paths.Field Ω) (φ : ℕ → ℕ) (Q : Measure (Ω × Space))
    [IsProbabilityMeasure Q] (X : Ω → Ξ) (Y : Sample Q → Ξ) : Prop :=
  TendstoInDistribution (fun i ω => ((path u ω,path (V (φ i)) ω),X ω)) atTop
    (fun z => ((path u (old Q z),addedPath Q z),Y z)) (fun _ => P) (prob Q)

theorem FullLaw.replace (l : FullLaw P u V φ Q X Y)
    {Y' : Sample Q → Ξ} (e : Y' =ᵐ[prob Q] Y) : FullLaw P u V φ Q X Y' := by
  unfold FullLaw at *
  apply l.congr (fun _ => Filter.EventuallyEq.rfl)
  filter_upwards [e] with z hz
  exact Prod.ext rfl hz.symm

theorem FullLaw.amplitude (l : FullLaw P u V φ Q X Y)
    (hφ : StrictMono φ) (h : RootAux.Admissible a γ) (T : ℕ) :
    TendstoInDistribution
      (fun i ω => (((path u ω,path (V (φ i)) ω),X ω), (constants h).truncated T (φ i + 1)
        (path u ω,path (V (φ i)) ω))) atTop
      (fun z => (((path u (old Q z),addedPath Q z),Y z),
        (constants h).amplitude T (path u (old Q z),addedPath Q z)))
      (fun _ => P) (prob Q) := by
  let : MetricSpace Ξ := TopologicalSpace.metrizableSpaceMetric _
  exact (constants h).joined (E:=(Space × Space) × Ξ)
    (X:=fun i ω => ((path u ω,path (V (φ i)) ω),X ω))
    (Z:=fun z => ((path u (old Q z),addedPath Q z),Y z))
    (π:=Prod.fst) (k:=increasing φ) T continuous_fst
    (tendsto_atTop_mono (f:=φ) (fun i => Nat.le_succ _) hφ.tendsto_atTop) l

/-- Include the entire Polish observation in the subsequence construction.
Both recorded-integral arrays are projections of this same observation. -/
theorem extract_full (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (mx : Measurable X) {R : Ξ → ArrayR × ArrayR} (cr : Continuous R) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Space)) (_ : IsProbabilityMeasure Q),
      Joint P u V (fun ω => (R (X ω)).1) (fun ω => (R (X ω)).2) Q φ ∧
      FullLaw P u V φ Q X (X ∘ old Q) := by
  have c := tight_from_lower s q
  have hm := path_meas (Group02.RegDensity.pred s) (Group02.RegDensity.represented s)
  have : Nonempty Space := (nonempty_of_isProbabilityMeasure P).map (path u)
  let E := (ℕ → Space) × Space × Ξ
  let G : Ω → E := fun ω => (fun i => path (V i) ω,path u ω,X ω)
  have hg : Measurable G := (Measurable.of_eval c.measurable).prodMk (hm.prodMk mx)
  let x : ℕ → E → Space := fun i e => e.1 i
  have hx (i) : Measurable (x i) := (measurable_pi_apply i).comp measurable_fst
  obtain ⟨φ,Q,hQ,hφ,hq,hr,hl⟩ := relative_subseq (P:=P) hg hx c.tight
  let f : E × Space → (Space × Space) × Ξ := fun e => ((e.1.2.1,e.2),e.1.2.2)
  have hf : Continuous f := (continuous_fst.snd.fst.prodMk continuous_snd).prodMk continuous_fst.snd.snd
  have hlim := hl.continuous_comp hf
  have full : FullLaw P u V φ Q X (X ∘ old Q) := by
    let after := fun z : Sample Q => ((path u (old Q z),addedPath Q z),X (old Q z))
    have hme : Measurable after :=
      ((hm.comp (meas_old Q)).prodMk (meas_path Q)).prodMk (mx.comp (meas_old Q))
    refine ⟨hlim.forall_aemeasurable,hme.aemeasurable,?_⟩
    have he : ((prob Q).map after).toProbabilityMeasure =
        (Q.map (f ∘ fun z => (G z.1,z.2))).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      ext S hS
      change (prob Q).map after S = Q.map _ S
      have hf' : Measurable (f ∘ fun z : Ω × Space => (G z.1,z.2)) :=
        hf.measurable.comp ((hg.comp measurable_fst).prodMk measurable_snd)
      rw [Measure.map_apply hme hS,Measure.map_apply hf' hS]
      rfl
    exact hlim.tendsto.trans_eq (congrArg nhds he.symm)
  refine ⟨φ,Q,hQ,⟨hφ,hq,hr,?_⟩,full⟩
  let read : (Space × Space) × Ξ → RecordSpace := fun x => (x.1,R x.2)
  have hc : Continuous read := continuous_fst.prodMk (cr.comp continuous_snd)
  unfold FullLaw at full
  exact full.continuous_comp hc


end SHEUnified.TriHeat
end
