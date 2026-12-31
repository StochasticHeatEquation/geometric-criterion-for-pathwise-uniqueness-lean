import DF5R3JointFull

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Decode Lifting

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ} {L : Ω → B}
    {ξ η : B → FiniteMeasure ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem marks_transfer₂ {Q : Measure (Ω × Duo)} [IsProbabilityMeasure Q]
    (hq : Q.map Prod.fst = P) {E : Stable.MarkedPRM α (extended₂ Q) (joined₂ Q F)}
    (he : E.N = D.N ∘ outcome₂ Q) (hc : ∀ A, E.count A = D.count A ∘ outcome₂ Q)
    {A : Set (AllMarks α)} {T : Set (Couple.JumpIndex → ℝ)}
    (h : allMarks D ⁻¹' A =ᵐ[P] Couple.jumpCode D ⁻¹' T) :
    allMarks E ⁻¹' A =ᵐ[extended₂ Q] Couple.jumpCode E ⁻¹' T := by
  have hm : allMarks E = allMarks D ∘ outcome₂ Q := by
    funext z
    exact Prod.ext (congrFun he z) (funext fun a => congrFun (hc a) z)
  have hg : Couple.jumpCode E = Couple.jumpCode D ∘ outcome₂ Q := by
    funext z i
    exact congrArg (fun n : ℕ => (n:ℝ)) (congrFun (hc (Couple.jumpCell α i)) z)
  rw [hm,hg]
  exact (preserves₂ hq).quasiMeasurePreserving.ae h

theorem jump_pair_full (hL : Measurable[F 0] L) (hξ : Measurable ξ) (hη : Measurable η)
    (hx : Shift.JumpEvolution D γ (ξ ∘ L) X u)
    (hy : Shift.JumpEvolution D γ (η ∘ L) Y v) :
    ∃ K : Kernel B (PairFull (AllMarks α)), IsMarkovKernel K ∧
      HasCondDistrib (pack X Y u v (allMarks D)) L K P ∧
      ∀ᵐ b ∂P.map L, let Q := fibre₂ D u v L b;
        ∃ (E : Stable.MarkedPRM α (extended₂ Q) (joined₂ Q F))
          (X' Y' : Paths.Process (Extension₂ Q)),
          E.N = D.N ∘ outcome₂ Q ∧ (∀ A, E.count A = D.count A ∘ outcome₂ Q) ∧
          Shift.JumpStart E γ (fun _ => ξ b) X' (leftM Q) ∧
          Shift.JumpStart E γ (fun _ => η b) Y' (rightM Q) ∧
          (extended₂ Q).map (pack X' Y' (leftM Q) (rightM Q) (allMarks E)) = K b := by
  obtain ⟨S,hS,hfull,hg⟩ := full_set (conditional_jump_pair hL hξ hη hx hy)
  let Q := fun i : ↥S => fibre₂ D u v L i.val
  let M := fun i : ↥S => extended₂ (Q i)
  have hw (i : ↥S) : JumpPairOutput D γ u v L i.val (ξ i.val) (η i.val) := hg i
  unfold JumpPairOutput at hw
  try dsimp only at hw
  choose E X' Y' hY using hw
  let a := fun i : ↥S => leftM (Q i)
  let c := fun i : ↥S => rightM (Q i)
  have x (i) : Shift.JumpEvolution (E i) γ (fun _ => ξ i.val) (X' i) (a i) := (hY i).2.2.1.1
  have y (i) : Shift.JumpEvolution (E i) γ (fun _ => η i.val) (Y' i) (c i) := (hY i).2.2.2.1.1
  let A := pack X Y u v (allMarks D)
  let A' := fun i : ↥S => pack (X' i) (Y' i) (a i) (c i) (allMarks (E i))
  let R := marks₂ D u v
  let R' := fun i : ↥S => marks₂ (E i) (a i) (c i)
  have hA : Measurable A :=
    (meas_full hx.paths (jump_local hx) (meas_allMarks D)).prodMk
      (meas_full hy.paths (jump_local hy) (meas_allMarks D))
  have hA' (i) : Measurable (A' i) :=
    (meas_full (x i).paths (jump_local (x i)) (meas_allMarks (E i))).prodMk
      (meas_full (y i).paths (jump_local (y i)) (meas_allMarks (E i)))
  have hR : Measurable R :=
    ((stable_pair_meas D hx.paths.predictable (jump_local hx)).fst.prodMk
      (Couple.measurable_jumpCode D)).prodMk
      (stable_pair_meas D hy.paths.predictable (jump_local hy)).fst
  have hR' (i) : Measurable (R' i) :=
    ((stable_pair_meas (E i) (x i).paths.predictable (jump_local (x i))).fst.prodMk
      (Couple.measurable_jumpCode (E i))).prodMk
      (stable_pair_meas (E i) (y i).paths.predictable (jump_local (y i))).fst
  have law (i : ↥S) : (M i).map (R' i) = condDistrib R L P i.val := (hY i).2.2.2.2
  have hx₀ : Represents P (Prod.fst ∘ A) (Prod.fst ∘ R) :=
    represents_full hx.paths (jump_local hx) (allMarks D) (Couple.jumpCode D)
  have hy₀ : Represents P (Prod.snd ∘ A) (sndRecord ∘ R) :=
    represents_full hy.paths (jump_local hy) (allMarks D) (Couple.jumpCode D)
  have hx' (i) : Represents (M i) (Prod.fst ∘ A' i) (Prod.fst ∘ R' i) :=
    represents_full (x i).paths (jump_local (x i)) (allMarks (E i)) (Couple.jumpCode (E i))
  have hy' (i) : Represents (M i) (Prod.snd ∘ A' i) (sndRecord ∘ R' i) :=
    represents_full (y i).paths (jump_local (y i)) (allMarks (E i)) (Couple.jumpCode (E i))
  have hc : (inferInstance : MeasurableSpace (PairFull (AllMarks α))) ≤
      compared P A R (Δ:=fun i : ↥S => Extension₂ (Q i))
        (m':=fun i => inferInstanceAs (MeasurableSpace (Extension₂ (Q i)))) M A' R' := by
    refine two_compared (compare_full hx₀ hx' ?_) (compare_full hy₀ hy' ?_)
    all_goals
      intro U hU
      obtain ⟨T,hT,ht⟩ := marks_event D hU
      exact ⟨T,hT,ht,fun i => marks_transfer₂ (Q:=Q i)
        (first_law₂ P _) (hY i).1 (hY i).2.1 ht⟩
  obtain ⟨K,hK,hl,hk⟩ := assemble (hL.mono (F.le _) le_rfl) hS hfull
    hA hR hA' hR' law hc
  refine ⟨K,hK,hl,?_⟩
  filter_upwards [hfull] with b hb
  let i : ↥S := ⟨b,hb⟩
  exact ⟨E i,X' i,Y' i,(hY i).1,(hY i).2.1,(hY i).2.2.1,(hY i).2.2.2.1,hk i⟩

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.marks_transfer₂
#print axioms SHEUnified.Group11.Fibre.DF5.marks_transfer₂
#check @SHEUnified.Group11.Fibre.DF5.jump_pair_full
#print axioms SHEUnified.Group11.Fibre.DF5.jump_pair_full
