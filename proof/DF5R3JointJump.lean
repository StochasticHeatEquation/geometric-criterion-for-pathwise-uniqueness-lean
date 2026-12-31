import DF5R3MarkDriver

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Unified.Stable
namespace Lifting
open SHEUnified.Group11.Fibre.Mark


variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {α : Index} {D : MarkedPRM α P F}
    {L : Ω → B} {ξ η : B → FiniteMeasure ℝ} {γ : ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}

def jumpDuo (D : MarkedPRM α P F) (u v : Paths.Field Ω) (ω : Ω) : Duo :=
  (jumpPair D u ω,path v ω)

def marks₂ (D : MarkedPRM α P F) (u v : Paths.Field Ω) (ω : Ω) : Echo (Couple.JumpIndex → ℝ) :=
  ((path u ω,Couple.jumpCode D ω),path v ω)

abbrev fibre₂ (D : MarkedPRM α P F) (u v : Paths.Field Ω) (L : Ω → B) (b : B) :=
  P.compProd (draw₂ D L (jumpDuo D u v) b)

abbrev leftM (Q : Measure (Ω × Duo)) := display (Prod.fst ∘ Prod.fst ∘ added₂ Q)
abbrev rightM (Q : Measure (Ω × Duo)) := display (Prod.snd ∘ added₂ Q)

def JumpPairOutput (D : MarkedPRM α P F) (γ : ℝ) (u v : Paths.Field Ω)
    (L : Ω → B) (b : B) (μ ν : FiniteMeasure ℝ) : Prop :=
  let Q := fibre₂ D u v L b
  ∃ (E : MarkedPRM α (extended₂ Q) (joined₂ Q F)) (X Y : Paths.Process (Extension₂ Q)),
    E.N = D.N ∘ outcome₂ Q ∧
    (∀ A, E.count A = D.count A ∘ outcome₂ Q) ∧
    Shift.JumpStart E γ (fun _ => μ) X (leftM Q) ∧
    Shift.JumpStart E γ (fun _ => ν) Y (rightM Q) ∧
    (extended₂ Q).map (marks₂ E (leftM Q) (rightM Q)) = condDistrib (marks₂ D u v) L P b

theorem conditional_jump_pair (hL : Measurable[F 0] L)
    (hξ : Measurable ξ) (hη : Measurable η)
    (hx : Shift.JumpEvolution D γ (ξ ∘ L) X u)
    (hy : Shift.JumpEvolution D γ (η ∘ L) Y v) :
    ∀ᵐ b ∂P.map L, JumpPairOutput D γ u v L b (ξ b) (η b) := by
  let R := jumpDuo D u v
  have hu := hx.paths.predictable
  have hv := hy.paths.predictable
  have hR : Measurable R :=
    (stable_pair_meas D hu (jump_local hx)).prodMk (stable_pair_meas D hv (jump_local hy)).fst
  have hp (t) : now₂ R t ≤ F t :=
    sup_le (stable_past D hu (jump_local hx) t) (stable_past D hv (jump_local hy) t)
  have ha : Admissible α.val γ :=
    ⟨α.property.1,α.property.2.le,hx.admissible.1,hx.admissible.2⟩
  have hL' := (hL.mono (F.le _) le_rfl).aemeasurable (μ:=P)
  have h₁ := condDistrib_comp hL' hR.aemeasurable measurable_fst
  have h₂ := condDistrib_comp hL' hR.aemeasurable meas_second
  filter_upwards [initial_jump_replay hL hξ hx,initial_jump_replay hL hη hy,
    causal_draw₂ D hL hR hp, mix_driver₂ D hL hR (stable_counts D),
    mix_driver₂ D hL hR (code_counts D),h₁,h₂] with b rx ry hk hs hc h₁' h₂'
  rw [Kernel.map_apply _ measurable_fst] at h₁'
  rw [Kernel.map_apply _ meas_second] at h₂'
  let Q := fibre₂ D u v L b
  let E := driver₂M D hk
  let A := Prod.fst ∘ Prod.fst ∘ added₂ Q
  let B' := Prod.snd ∘ added₂ Q
  let Z := echo (Limit.stable E) (added₂ Q)
  have hz : Measurable Z :=
    ((meas_added₂ Q).fst.fst.prodMk (stable_meas E)).prodMk (meas_added₂ Q).snd
  have he : (extended₂ Q).map Z = condDistrib R L P b := by
    refine Eq.trans (b:=(extended₂ Q).map (echo (Limit.stable D ∘ outcome₂ Q) (added₂ Q))) ?_ hs
    exact Measure.map_congr ((stable_driver₂ D hk).mono fun z hz' =>
      congrArg (fun r => ((A z,r),B' z)) hz')
  have e₁ : (extended₂ Q).map (fun z => (A z,Limit.stable E z)) =
      condDistrib (jumpPair D u) L P b := by
    change (extended₂ Q).map (Prod.fst ∘ Z) = _
    rw [← Measure.map_map measurable_fst hz,he]
    exact h₁'.symm
  have e₂ : (extended₂ Q).map (fun z => (B' z,Limit.stable E z)) =
      condDistrib (jumpPair D v) L P b := by
    change (extended₂ Q).map (second ∘ Z) = _
    rw [← Measure.map_map meas_second hz,he]
    exact h₂'.symm
  have vis₁ (t) : seen A t ≤ joined₂ Q F t :=
    (seen_now (Prod.fst ∘ added₂ Q) t).trans (le_trans le_sup_left (added_both Q F t))
  have vis₂ (t) : seen B' t ≤ joined₂ Q F t :=
    (seen_now (second ∘ added₂ Q) t).trans (le_trans le_sup_right (added_both Q F t))
  obtain ⟨X',xx,_,px,_⟩ := jump_output (D:=E) (Z:=A) ha rx
    (meas_added₂ Q).fst.fst vis₁ e₁
  obtain ⟨Y',yy,_,py,_⟩ := jump_output (D:=E) (Z:=B') ha ry
    (meas_added₂ Q).snd vis₂ e₂
  refine ⟨E,X',Y',rfl,fun _ => rfl,xx,yy,?_⟩
  change (extended₂ Q).map (marks₂ E (display A) (display B')) = _
  unfold marks₂
  rw [px,py]
  exact hc

end Lifting

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.Lifting.marks₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.marks₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.JumpPairOutput
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.JumpPairOutput
#check @SHEUnified.Group11.Fibre.DF5.Lifting.conditional_jump_pair
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.conditional_jump_pair
