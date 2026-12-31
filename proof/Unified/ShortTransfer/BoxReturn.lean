import Unified.ShortTransfer.BoxPair
import L07Entry
import Unified.Local16.StrongV8Actual

/-! Original uniform-regularized-box-return-proof. The retained process
is constructed on an actual filtered extension of the given old noise;
the full extension process is identified with the original path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem CriticalGeometry
open Unified Unified.Local16 Unified.Local16.Strong
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath Enlarged enlarged jointFiltration old)
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] Run.m Run.prob Run.complete Run.right
universe u v

theorem box_pull_probability {Ω Δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} {p : Δ → Ω}
    {X : Paths.Process Ω} {Z : Paths.Process Δ} {b k L : ℝ}
    (hp : MeasurePreserving p Q P) (hx : Measurable (X (1-b).toNNReal))
    (hb : 0 < b) (he : ∀ᵐ z ∂Q, Z (1-b).toNNReal z = X (1-b).toNNReal (p z)) :
    Q (boxEvent Z b k L) = P (boxEvent X b k L) := by
  have eq : boxEvent Z b k L =ᵐ[Q] p ⁻¹' boxEvent X b k L := by
    filter_upwards [he] with z hz
    simp only [boxEvent,mem_setOf_eq,mem_preimage,hz]
  rw [measure_congr eq,hp.measure_preimage (boxEvent_meas (k:=k) (L:=L) hx hb).nullMeasurableSet]

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a γ b L ε r k M ξ R : ℝ} {d : ClockRoot.Driver P F a} {μ : State}
  {X : Paths.Process Ω} {u₀ : Paths.Field Ω}

theorem actual_box_return_from_cut (fixed : Fixed a)
    (q : SchemePath d fixed.scheme γ μ X u₀)
    (hb : b ∈ Ioo (0:ℝ) 1) (hε : 0 < ε)
    (hξ : fixed.ξ ≤ ξ) (hA : Icc (-R) R ⊆ fixed.A)
    (hstart : truncateStart μ M ∈ starts L M)
    (cost : b^(-k)*heatMoment (discardedStart μ M) (1+127*b) ≤ 4*ε*b^r)
    (compact : ∀ w : RegularRun.{u} a γ b, w.ξ ≤ ξ → Icc (-R) R ⊆ w.A →
      w.start ∈ starts L M → ENNReal.ofReal (6*b^r) ≤
        w.run.P (targetEvent w.run.X b k L ε)) :
    ENNReal.ofReal (4*b^r) ≤ P (boxEvent X b k L) := by
  let starts₀ : Bool → State := fun i => if i then μ else truncateStart μ M
  have le : (starts₀ false).toMeasure ≤ (starts₀ true).toMeasure := truncate_le μ M
  cases d with
  | white W =>
    change WhitePath W fixed.scheme γ μ X u₀ at q
    obtain ⟨Q,pQ,V,Z,v,hp,hfil,he,hz,ho⟩ :=
      white_series_above starts₀ W fixed.scheme q.range.1 q.range.2
    letI : IsProbabilityMeasure Q := pQ
    let wcut : RegularRun.{u} 2 γ b :=
      ⟨truncateStart μ M,fixed.ξ,fixed.pos,fixed.A,fixed.interval,fixed.bounded,fixed.full,
        ⟨Enlarged Q,enlarged Q,jointFiltration Q F,.white V,Z false,v false,hz false⟩⟩
    have low : ENNReal.ofReal (6*b^r) ≤ enlarged Q (targetEvent (Z false) b k L ε) :=
      compact wcut hξ hA hstart
    have ord : ∀ᵐ z ∂enlarged Q, ∀ t, (Z false t z).toMeasure ≤ (Z true t z).toMeasure :=
      ho.mono fun _ hw => hw false true le
    have ret : ENNReal.ofReal (4*b^r) ≤ enlarged Q (boxEvent (Z true) b k L) :=
      pair_box_return (d:=.white V) (M:=M) (b:=b) (k:=k)
        (hz true) (hz false) ord hb hε cost low
    have pulled := white_pull (b:=fixed) hp
      (fun t => Measurable.of_comap_le (hfil t))
      (fun A => EventuallyEq.of_eq (he A).symm) q
    have eq := pathwise_unique (d:=.white V) (b:=fixed) pulled (hz true)
    have atTime : ∀ᵐ z ∂enlarged Q, Z true (1-b).toNNReal z =
        X (1-b).toNNReal (old Q z) :=
      eq.mono fun _ hw => (hw.1 _).symm
    have hx : Measurable (X (1-b).toNNReal) :=
      (q.data.adapted _).mono (F.le _) le_rfl
    rwa [box_pull_probability (b:=b) (k:=k) (L:=L) hp hx hb.1 atTime] at ret
  | @marked α N =>
    change MarkedPath N fixed.scheme γ μ X u₀ at q
    obtain ⟨Q,pQ,V,Z,v,hp,hfil,_,he,hz,ho⟩ :=
      marked_series_above starts₀ N fixed.scheme q.range.1 q.range.2
    letI : IsProbabilityMeasure Q := pQ
    let wcut : RegularRun.{u} α.val γ b :=
      ⟨truncateStart μ M,fixed.ξ,fixed.pos,fixed.A,fixed.interval,fixed.bounded,fixed.full,
        ⟨Enlarged Q,enlarged Q,jointFiltration Q F,.marked V,Z false,v false,hz false⟩⟩
    have low : ENNReal.ofReal (6*b^r) ≤ enlarged Q (targetEvent (Z false) b k L ε) :=
      compact wcut hξ hA hstart
    have ord : ∀ᵐ z ∂enlarged Q, ∀ t, (Z false t z).toMeasure ≤ (Z true t z).toMeasure :=
      ho.mono fun _ hw => hw false true le
    have ret : ENNReal.ofReal (4*b^r) ≤ enlarged Q (boxEvent (Z true) b k L) :=
      pair_box_return (d:=.marked V) (M:=M) (b:=b) (k:=k)
        (hz true) (hz false) ord hb hε cost low
    have pulled := marked_pull (b:=fixed) hp
      (fun t => Measurable.of_comap_le (hfil t))
      (fun A => EventuallyEq.of_eq (he A).symm) q
    have eq := pathwise_unique (d:=.marked V) (b:=fixed) pulled (hz true)
    have atTime : ∀ᵐ z ∂enlarged Q, Z true (1-b).toNNReal z =
        X (1-b).toNNReal (old Q z) :=
      eq.mono fun _ hw => (hw.1 _).symm
    have hx : Measurable (X (1-b).toNNReal) :=
      (q.data.adapted _).mono (F.le _) le_rfl
    rwa [box_pull_probability (b:=b) (k:=k) (L:=L) hp hx hb.1 atTime] at ret

/-- Full original component, with actual ordinary solution, literal
zoom factor and uniform box starts; total initial mass is unrestricted. -/
theorem uniform_regularized_box_return {a γ b L ε r : ℝ}
    (ok : RootAux.Admissible a γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (hr : 0 < r) (hε : 0 < ε)
    (lower : ∀ x ∈ box (2*L), ∀ z : Run.{u} a γ b x .power,
      Full z.D γ x z.X z.ufield → ENNReal.ofReal (8*b^r) ≤
        z.P {ω | zoomState (z.X (1-b).toNNReal ω) b ((3-a)/(2*(a-a*γ))) 0 ∈ target L ε}) :
    ∃ ξ > (0:ℝ), ∃ R > (0:ℝ), ∀ w : RegularRun.{u} a γ b,
      w.ξ ≤ ξ → Icc (-R) R ⊆ w.A → w.start ∈ box L →
      ENNReal.ofReal (4*b^r) ≤
        w.run.P {ω | zoomState (w.run.X (1-b).toNNReal ω) b ((3-a)/(2*(a-a*γ))) 0 ∈ box L} := by
  let k := (3-a)/(2*(a-a*γ))
  obtain ⟨M,hM,cut⟩ := uniform_truncate (k:=k) (r:=r) hL hε hb
  obtain ⟨ξ,hξ,R,hR,compact⟩ := compact_original ok hb hL hr hε lower M hM
  have H : ∀ w : RegularRun.{u} a γ b, w.ξ ≤ ξ → Icc (-R) R ⊆ w.A →
      w.start ∈ starts L M → ENNReal.ofReal (6*b^r) ≤
        w.run.P (targetEvent w.run.X b k L ε) := compact
  refine ⟨ξ,hξ,R,hR,fun w hξ' hA hμ => ?_⟩
  let fix : Fixed a := ⟨w.ξ,w.pos,w.A,w.interval,w.bounded,w.full⟩
  have q : SchemePath w.run.D fix.scheme γ w.start w.run.X w.run.ufield := w.run.sol
  obtain ⟨hstart,cost⟩ := cut w.start hμ
  exact actual_box_return_from_cut fix q hb hε hξ' hA hstart cost H

#print axioms box_pull_probability
#print axioms actual_box_return_from_cut
#print axioms uniform_regularized_box_return
end SHEUnified.K3.Physical
