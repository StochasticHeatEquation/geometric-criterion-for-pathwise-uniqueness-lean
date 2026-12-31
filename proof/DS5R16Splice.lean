import DS5R16Switch
import DS5R16Band

/-! An actual causal first-point edit, including the raw bound one.
    All laws refer to the same process on the completed counting space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Trace
variable {ε d : ℝ} {T : Set ℝ≥0} {X : Set ℝ}

def up (W : Window a) (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d))
    (he : 0 < ε) (hd : 0 < d) : Switch W where
  L := low a ε d
  φ := shift a ε d
  mL := low_meas a ε d
  mφ := shift_meas a ε d
  time := fun _ => rfl
  into := by
    intro p hp lo
    rw [box] at hp ⊢
    exact ⟨hp.1,hp.2.1,(bump_inside he hd hp.2.2 (a:=a) lo).1⟩

def newValue (W : Window a) (ε d : ℝ) (ν : Input) :=
  bump a ε d (selector ν W.carrier).2.2

theorem Switch.replacement (b : Switch W) :
    ∀ᵐ ν ∂law a, let p := selector ν W.carrier
      (ν ∉ b.region → extend b.apply ν = ν) ∧
      (ν ∈ b.region → extend b.apply ν = replace ν p (b.φ p)) := by
  filter_upwards [ready_full W] with ν hv
  by_cases h : ν ∈ b.region <;> simp [DS5.Trace.extend,hv,Switch.apply,h]

theorem Switch.cost (b : Switch W) (rate : ((stream W).restrict b.L).map b.φ ≤ stream W) :
    RawCut a b.apply b.region 1 := by
  intro B mb
  rw [ENNReal.coe_one,one_mul]
  obtain ⟨D,md,hD⟩ := DS5.Trace.preimage (ready_full W)
    (m₁:=inferInstance) (m₂:=inferInstance) b.meas mb
  obtain ⟨E,me,hE⟩ := b.nullmeas
  have swap : extend b.apply ⁻¹' B ∩ b.region =ᵐ[law a] D ∩ E := by
    filter_upwards [hD,hE] with ν hd he using and_congr hd he
  rw [measure_congr swap]
  apply raw_test b.mφ b.time b.mL rate (md.inter me) mb
  filter_upwards [swap,b.replacement] with ν eq e h
  obtain ⟨hb,hc⟩ := eq.mpr h
  refine ⟨hc.1,hc.2,?_⟩
  rw [← e.2 hc]
  exact hb

variable (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d)) (he : 0 < ε) (hd : 0 < d)

theorem up_edit :
    let b := up W box he hd
    DS5.Config.Edit W (extend b.apply) b.region (newValue W ε d) := by
  let b := up W box he hd
  filter_upwards [b.replacement,samples (rawDriver a) W] with ν e good
  refine ⟨e.1,?_⟩
  intro hc
  let p := selector ν W.carrier
  have hp : p ∈ W.carrier := (selected good hc.1).1.1
  have mem := hp
  rw [box] at mem
  refine ⟨hc.1,(bump_inside he hd (a:=a) mem.2.2 hc.2).2,b.into p hp hc.2,e.2 hc⟩

theorem up_raw : RawCut a (up W box he hd).apply (up W box he hd).region 1 :=
  (up W box he hd).cost (stream_price W box he hd)

open SHEUnified.PairFive.Repair (Trial)
variable {q H b K A h : ℝ} {p n : Trial (probLaw a) (F a) q H b K A h}

/-- Original point scale with no externally supplied law, causality,
    first-selector, mark-count or likelihood bound. -/
theorem stable_row (hh : 0 < h)
    (physical : W.carrier = T ×ˢ (X ×ˢ bandAt ε (h ^ (3/(2*a.val)))))
    (he : 0 < ε)
    (inside : p.cut ⊆ N a ⁻¹' (up W physical he (Real.rpow_pos_of_pos hh _)).region)
    (early : ∀ y ∈ W.carrier, p.t-h.toNNReal < y.1)
    (both : n.w =ᵐ[probLaw a] p.w) :
    let θ := lift a (extend (up W physical he (Real.rpow_pos_of_pos hh _)).apply)
    (DS5.Grid.TestDensity (probLaw a) p.cut θ 1 ∧ n.w =ᵐ[probLaw a] p.w ∧
      (∀ᵐ x ∂(probLaw a).restrict p.cut, p.w (θ x) = p.w x)) ∧
    (∀ᵐ x ∂(probLaw a).restrict p.cut, ∃ y y' : Point,
        y.2.2 ≤ (1+ε) * h ^ (3/(2*a.val)) ∧ y'.2.2 ≤ (1+ε) * h ^ (3/(2*a.val)) ∧
        (driver a).N (θ x) + Measure.dirac y = (driver a).N x + Measure.dirac y') := by
  have pos := Real.rpow_pos_of_pos hh (3/(2*a.val))
  let b₁ := up W physical he pos
  refine splice_row (ready_full W) b₁.meas b₁.causal (up_edit physical he pos)
    (up_raw physical he pos) inside early ?_ both
  intro y hy
  rw [physical] at hy
  exact (div_le_iff₀ pos).mp hy.2.2.2

#print axioms up_edit
#print axioms up_raw
#print axioms stable_row
end DS5.Push
