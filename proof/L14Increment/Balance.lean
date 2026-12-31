import L14Increment.Heat
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}


open SHEClosed.Actual.Limit SHEClosed.Actual.Slice

def read (v : Paths.Field Ω) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ y, (v t ω y:ℝ) * (f.flow (r-t)).f y

variable [F.IsComplete P]
theorem balance (D : MarkedPRM a P F) (L : Layer a k) (μ : FiniteMeasure ℝ)
    (b : SHEClosed.Conditional.Scheme α) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
    (f : Resolve.Probe) (ht : 0 < t) (hr : (t:ℝ) < r) :
    let v := stage D L μ b hk hg
    ∀ᵐ ω ∂P, Integrable (fun y => (v t ω y:ℝ) * (f.flow (r-t)).f y) ∧
      read v f r t ω = start μ k f r + pre D L b γ v (back f r t) ω := by
  intro v
  have hv := stage_pred D L μ b hk hg
  obtain ⟨hη,hi⟩ := finite_on_boxes b hg.1 hg.2 hv (boxes D L).1 (boxes D L).2 1
  filter_upwards [hi,(boxes D L).1,sparse_history D L,no_atom D L t] with ω hw hν hs hn
  obtain ⟨hN,hj⟩ := hw
  have hm := eval_field hv ω
  have hmark := mark_meas (u:=v) b γ k ω hm
  let I := initial μ hk
  let N := Limit.source hmark (hj t).1
  let B := Limit.source hmark (hj t).2
  let g := (f.flow (r-t)).f
  have hx : ∀ y, (v t ω y : ℝ) = superpose I N B t y := by
    intro y
    rw [superpose,initial_heat _ _ (NNReal.coe_pos.mpr ht),
      source_heat _ _ le_rfl,source_heat _ _ le_rfl]
    exact pointwise_stage D L μ b hk hg hν (hs t) ht y
  have hd : (fun y => (v t ω y : ℝ) * g y) =
      (fun y => Limit.density I t y * g y + Limit.density N t y * g y -
        Limit.density B t y * g y) := by
    funext y
    rw [hx,superpose,sub_mul,add_mul]
  have hI := density_int I g t
  have hS := density_int N g t
  have hB := density_int B g t
  constructor
  · rw [hd]
    exact (hI.add hS).sub hB
  have h0 : ∀ᵐ z ∂(volume : Measure ℝ), I.s z ≠ t := ae_of_all _ fun _ => ht.ne
  have eN := no_diagonal N g hn
  have eB := no_diagonal B g (no_rate_atom L t)
  have eI := no_diagonal I g h0
  change (∫ y, (v t ω y:ℝ) * g y) = _
  have hJ : Integrable (fun y => Limit.density I t y * g y + Limit.density N t y * g y) volume := hI.add hS
  rw [hd,integral_sub hJ hB,MeasureTheory.integral_add hI hS,eI,eN,eB]
  unfold g I N B
  rw [start_eq μ hk f hr,response_eq _ _ f hr,response_eq _ _ f hr,add_sub_assoc]
  rfl

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.balance
