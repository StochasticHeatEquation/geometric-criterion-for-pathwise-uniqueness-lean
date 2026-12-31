import Unified.L15Boundary.BeforeTrial
import DS5ReadRows
import DS5GateBefore09

/-! At the start the killed measure can already have lost mass
outside the open interval. Its pairing still reads the full displacement. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ q H a K A h d b B p₀ k : ℝ} {J : ℕ}
    {p n : Trial P F q H a K A h} {δ : Ω → State}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}

omit [IsProbabilityMeasure Q] in
theorem survival_outside_first (sch : FarPair.Schedule Ξ Q W p.t p.x p.J)
    (y : ℝ) (hy : y ∉ p.J p.t) : FarPair.survival Q W p.J p.t 2 y = 0 := by
  unfold FarPair.survival Measure.real
  have empty : Q {z | ∀ u ∈ Icc p.t (2:ℝ≥0), y + W (u-p.t) z ∈ p.J u} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [sch.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with z hz hit
    have mem := hit p.t ⟨le_rfl,p.time⟩
    rw [tsub_self,hz,add_zero] at mem
    exact hy mem
  rw [empty,ENNReal.toReal_zero]

/-- Same measure on the open interval suffices at the initial time. -/
theorem first_reading (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (sch : FarPair.Schedule Ξ Q W p.t p.x p.J)
    (ν : ℝ≥0 → Ω → State)
    (start : ∀ᵐ z ∂P.restrict p.cut,
      (ν p.t z).toMeasure.restrict (p.J p.t) = (δ z).toMeasure.restrict (p.J p.t))
    (pair : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ z ∂P,
      p.X v r z = ∫ y, FarPair.survival Q W p.J r v y ∂(ν r z).toMeasure) :
    DS5.Cut.StartReading p δ W Q J := by
  filter_upwards [start,ae_restrict_of_ae
    (pair 2 ⟨p.time,le_rfl⟩ p.t ⟨le_rfl,p.time⟩)] with z hz obs
  have eq (μ : Measure ℝ) :
      (∫ y in p.J p.t, FarPair.survival Q W p.J p.t 2 y ∂μ) =
        ∫ y, FarPair.survival Q W p.J p.t 2 y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (survival_outside_first (p:=p) sch)
  rw [obs,← charge_eq tube mesh small sch,← eq (ν p.t z).toMeasure,← eq (δ z).toMeasure,hz]

def FirstTest (p : Trial P F q H a K A h) (δ : Ω → State) (J : ℕ) : Prop :=
  CanonicalTube p J ∧
  ∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
    (W : ℝ≥0 → Ξ → ℝ) (ν : ℝ≥0 → Ω → State),
    FarPair.Schedule Ξ Q W p.t p.x p.J ∧
    (∀ r ∈ Icc p.t 2, ∀ᵐ z ∂P, (ν r z).toMeasure (p.J r)ᶜ = 0) ∧
    (∀ r ∈ Icc p.t 2, ∀ᵐ z ∂P, p.mass r z = (ν r z).toMeasure.real univ) ∧
    (∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ z ∂P,
      p.X v r z = ∫ y, FarPair.survival Q W p.J r v y ∂(ν r z).toMeasure) ∧
    ∀ᵐ z ∂P.restrict p.cut,
      (ν p.t z).toMeasure.restrict (p.J p.t) = (δ z).toMeasure.restrict (p.J p.t)

omit [IsProbabilityMeasure P] in
theorem FirstTest.killed (row : FirstTest.{u,w} p δ J) : ∃ Ξ : Type w, p.KilledAt Ξ := by
  obtain ⟨_,Ξ,m,Q,ip,W,ν,sch,sup,ma,pa,_⟩ := row
  exact ⟨Ξ,m,Q,ip,W,ν,sch,sup,ma,pa⟩

theorem FirstTest.read (row : FirstTest.{u,w} p δ J) (mesh : h = s J) (small : h ≤ 1/8) :
    ∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
      (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q ∧ DS5.Cut.StartReading p δ W Q J := by
  obtain ⟨tube,Ξ,m,Q,ip,W,ν,sch,_,_,pa,st⟩ := row
  exact ⟨Ξ,m,Q,ip,W,sch.brownian,first_reading tube mesh small sch ν st pa⟩

theorem FirstTest.mean (row : FirstTest.{u,w} p δ J) (mesh : h = s J) (small : h ≤ 1/8) :
    ∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
      (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q ∧ DS5.Cut.InitialMean p δ W Q J := by
  obtain ⟨Ξ,m,Q,ip,W,hW,read⟩ := row.read mesh small
  refine ⟨Ξ,m,Q,ip,W,hW,?_⟩
  filter_upwards [(balance_iff p).mp (trial_balance p),read] with z he hr
  exact he.trans hr

/-- Choose the early cut by L09. The trial realization is performed
after the choice. No separate conditional mean estimate is an input. -/
theorem realize_ticket {θ : Ω → Ω} {X : Paths.Process Ω}
    {Z : ClockRoot.Driver P F α} {E : Type}
    (hit : DS5.Gate09.Ticket p X θ δ Z k d B p₀) (mesh : h = s J) (small : h ≤ 1/8) :
    ∃ S : Set Ω, MeasurableSet[F p.t] S ∧
      (∀ᵐ z ∂P, z ∈ S → z ∈ DS5.Gate09.selected p X θ δ Z k d B ∧ θ z ≠ z) ∧
      ∀ (r n : Trial P F q H a K A h) (fut : ℝ≥0 → Ω → E) (η : Ω → Ω),
        r.t = p.t → r.x = p.x → r.w =ᵐ[P] p.w → (∀ᵐ z ∂P, z ∈ r.cut ↔ z ∈ S) →
        EditsAt r n X fut θ η δ b → FirstTest.{u,w} r δ J →
        Before.{u,w} r n X θ fut k b p₀ J := by
  obtain ⟨S,ms,sel,_,run⟩ := DS5.Gate09.choose_before.{u,w} (E:=E) (b:=b) hit
  exact ⟨S,ms,sel,fun r n fut η t x a cut e f =>
    run r n fut η J t x a cut e (f.mean mesh small)⟩

end SHEUnified.PairFive.Separate
