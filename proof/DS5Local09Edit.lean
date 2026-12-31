import DS5GateS25Order09
import R7Reader

/-! Comparison at the very first lower half-band point in the physical cell.
The full involution is only identified on its lower side. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open Unified.Local16 Unified.Local17 Unified.Stable Group17.StableArray
open G23.JointLaw (MarkedData MarkedLaw)
open DS5.Config (Sample probLaw driver)
open Unified.Local17.Zoom.Jump (markUnit)
open scoped NNReal ENNReal ProbabilityTheory
namespace DotCM.Fields.L09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000
universe w
variable {α : Stable.Index} {γ : ℝ} {b : Strong.Fixed α.val}
    {ρ : Measure MarkedData} {K : Strong.Laws MarkedData} [IsMarkovKernel K]
    {r : Strong.Reader MarkedData} {μ : Strong.State}
    {s h : ℝ≥0} {x c ε : ℝ} {hh : 0 < h} {hc : 1 < c}

theorem cell_eq (α : Stable.Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ)
    (he : 0 < ε) (hc : 1 < 1+ε) :
    (DS5.Push.cell α (s+h) x ε h (NNReal.coe_pos.mpr hh)).carrier =
      (Gate.actualBand α s hh x hc).carrier := by
  have e : DS5.Push.times (s+h) h = Gate.calendar s h := by
    ext u
    change (↑(s+h) : ℝ) - ↑h + ↑h/4 ≤ (u:ℝ) ∧
        (u:ℝ) ≤ (↑(s+h) : ℝ) - ↑h + ↑h/2 ↔
        s + h/4 ≤ u ∧ u ≤ s + h/2
    simp only [NNReal.coe_add,add_sub_cancel_right]
    constructor
    · rintro ⟨l,r⟩
      constructor
      · apply NNReal.coe_le_coe.mp
        simpa using l
      · apply NNReal.coe_le_coe.mp
        simpa using r
    · rintro ⟨l,r⟩
      exact ⟨by simpa using NNReal.coe_le_coe.mpr l,by simpa using NNReal.coe_le_coe.mpr r⟩
  dsimp only [DS5.Push.cell,Gate.actualBand]
  rw [e] <;> rfl

theorem selector_of_first {W : Window α} {ν : Measure Point} {p : Point}
    (hν : DS5.First.Good ν W.carrier) (hp : Gate.first W p ν) :
    ν W.carrier ≠ 0 ∧ DS5.First.selector ν W.carrier = p := by
  have hp' : ν {p} ≠ 0 := ne_of_eq_of_ne hp.2.2.2 one_ne_zero
  have hn : ν W.carrier ≠ 0 := fun h0 =>
    hp' (measure_mono_null (singleton_subset_iff.mpr hp.2.1) h0)
  have hz : ν (Gate.through W p \ {p}) = 0 := by
    rw [measure_sdiff (show {p} ⊆ Gate.through W p from
      singleton_subset_iff.mpr ⟨hp.2.1,le_rfl⟩)
      (measurableSet_singleton p).nullMeasurableSet (by rw [hp.2.2.2]; simp),
      hp.2.2.1,hp.2.2.2,tsub_self]
  refine ⟨hn,DS5.First.unique hν ⟨⟨hp.2.1,hp'⟩,?_⟩ (DS5.First.selected hν hn)⟩
  intro y hy
  by_contra! ht
  have hne : y ≠ p := fun he => ht.ne (congrArg Prod.fst he)
  exact hy.2 (measure_mono_null (show {y} ⊆ Gate.through W p \ {p} from
    singleton_subset_iff.mpr ⟨⟨hy.1,ht.le⟩,hne⟩) hz)

theorem physical_replace (α : Stable.Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ)
    (he : 0 < ε) (hc : 1 < 1+ε) {ν : Measure Point} {p : Point}
    (hp : Gate.first (Gate.actualBand α s hh x hc) p ν)
    (lo : Gate.rank α (1+ε) (p.2.2 / markUnit α h) < 1/2) :
    Gate.physicalEdit α s hh x hc ν =
      DS5.First.replace ν p (DS5.Push.shift α ε (markUnit α h) p) := by
  let B := Gate.actualBand α s hh x hc
  have id : Gate.without ν p + Measure.dirac p = ν := Gate.split_first B hp
  have E : Gate.act B (Gate.swapAt α h (1+ε)) ν =
      Gate.without ν p + Measure.dirac (Gate.swapAt α h (1+ε) p) := by
    have ins : Gate.first B p (Gate.without ν p + Measure.dirac p) := by rw [id]; exact hp
    have g := Gate.act_insert B ins (Gate.swapAt_law α s hh x hc).measurable
    rw [id] at g
    exact g
  have eq : Gate.swapAt α h (1+ε) p = DS5.Push.shift α ε (markUnit α h) p := by
    have hz : p.2.2 / markUnit α h ∈ Icc 1 (1+ε) := hp.2.1.2.2
    have eh := (Gate.exchange_up α hc hz lo).2
    change (p.1,p.2.1,markUnit α h * Gate.exchange α (1+ε) (p.2.2 / markUnit α h)) =
      (p.1,p.2.1,DS5.Marks.raiseMark α ε (p.2.2 / markUnit α h) * markUnit α h)
    rw [eh,mul_comm (markUnit α h)] <;> rfl
  rw [eq] at E
  exact E

theorem same_edit_low (α : Stable.Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ)
    (he : 0 < ε) (hc : 1 < 1+ε) :
    let B := DS5.Push.upper α (s+h) x ε h he (NNReal.coe_pos.mpr hh)
    ∀ᵐ z ∂probLaw α, (driver α).N z ∈ Gate.beforeLow α s hh x hc →
      z ∈ B.active ∧ (driver α).N (B.transform z) =
        Gate.physicalEdit α s hh x hc ((driver α).N z) := by
  intro B
  let W := DS5.Push.cell α (s+h) x ε h (NNReal.coe_pos.mpr hh)
  have e : W.carrier = (Gate.actualBand α s hh x hc).carrier := cell_eq α s hh x he hc
  filter_upwards [(DS5.Config.N_preserving α).quasiMeasurePreserving.ae B.replacement,
    DS5.First.samples (driver α) (Gate.actualBand α s hh x hc)] with z rep hg hz
  obtain ⟨p,hp,lo⟩ := hz
  obtain ⟨ne,eq⟩ := selector_of_first hg hp
  have eq' : DS5.First.selector ((driver α).N z) W.carrier = p := by rw [e,eq]
  have hB : z ∈ B.active := by
    change (driver α).N z W.carrier ≠ 0 ∧
      Gate.rank α (1+ε) ((DS5.First.selector ((driver α).N z) W.carrier).2.2 / markUnit α h) < 1/2
    rw [eq',e]
    exact ⟨ne,lo⟩
  refine ⟨hB,?_⟩
  have moved : (driver α).N (B.transform z) = DS5.First.replace ((driver α).N z)
      (DS5.First.selector ((driver α).N z) W.carrier)
      (B.φ (DS5.First.selector ((driver α).N z) W.carrier)) := rep.2 hB
  rw [moved,eq']
  exact (physical_replace α s hh x he hc hp lo).symm

#print axioms cell_eq
#print axioms selector_of_first
#print axioms physical_replace
#print axioms same_edit_low
end DotCM.Fields.L09
