import Unified.DotTakeover.B31.HistoryEvents

/-! Conditional laws of actual paths, space-time density classes and
full driving objects. Equality is on each entire product sigma-field. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace TopologicalSpace
namespace Decode


variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ} {L : Ω → B}
    {ξ : B → FiniteMeasure ℝ} {v : Paths.Field Ω} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem white_full (hL : Measurable[F 0] L) (hξ : Measurable ξ)
    (h : Shift.WhiteEvolution W γ (ξ ∘ L) X v) :
    ∃ K : Kernel B (Full AllWhite), IsMarkovKernel K ∧
      HasCondDistrib (full X v (allWhite W)) L K P ∧
      ∀ᵐ b ∂P.map L, let ν := fibreLaw (whitePair W v) L P b;
        ∃ (V : WhiteNoise (sampleLaw ν) (filtration ν)) (Y : Paths.Process (Samples ν)),
          Shift.WhiteStart V γ (fun _ => ξ b) Y (density ν) ∧
          Identifies (sampleLaw ν) (density ν) Y ∧
          (sampleLaw ν).map (full Y (density ν) (allWhite V)) = K b := by
  obtain ⟨S,hS,hfull,hg⟩ := full_set (initial_white hL hξ h)
  let ν := fun i : ↥S => fibreLaw (whitePair W v) L P i.val
  let M := fun i : ↥S => sampleLaw (ν i)
  have hw (i : ↥S) : WhiteOutput γ (ξ i.val) (ν i) := hg i
  unfold WhiteOutput at hw
  choose V Y hY using hw
  let A := full X v (allWhite W)
  let A' := fun i : ↥S => full (Y i) (density (ν i)) (allWhite (V i))
  let R := whitePair W v
  let R' := fun i : ↥S => whitePair (V i) (density (ν i))
  have hA : Measurable A := meas_full h.paths (white_local h) (meas_allWhite W)
  have hA' (i) : Measurable (A' i) := meas_full (hY i).1.1.paths
    (white_local (hY i).1.1) (meas_allWhite (V i))
  have hR : Measurable R := white_pair_meas W h.paths.predictable (white_local h)
  have hR' (i) : Measurable (R' i) :=
    white_pair_meas (V i) (hY i).1.1.paths.predictable (white_local (hY i).1.1)
  have law (i : ↥S) : (M i).map (R' i) = condDistrib R L P i.val := (hY i).2.2.2.2
  have hrep : Represents P A R :=
    represents_full h.paths (white_local h) (allWhite W) (Limit.white W)
  have hrep' (i) : Represents (M i) (A' i) (R' i) :=
    represents_full (hY i).1.1.paths (white_local (hY i).1.1)
      (allWhite (V i)) (Limit.white (V i))
  obtain ⟨d,hd,he⟩ := white_read W h.paths.predictable (white_local h)
  have hc : (inferInstance : MeasurableSpace (Full AllWhite)) ≤
      compared P A R (Δ:=fun i : ↥S => Samples (ν i))
        (m':=fun i => inferInstanceAs (MeasurableSpace (Samples (ν i)))) M A' R' := by
    refine compare_full hrep hrep' ?_
    intro U hU
    obtain ⟨T,hT,ht,ht'⟩ := white_event W he hU
    exact ⟨d ⁻¹' T,hT.preimage hd,ht,
      fun i => white_event_transfer W (V i) hd he hU hT ht'⟩
  obtain ⟨K,hK,hl,hk⟩ := assemble (hL.mono (F.le _) le_rfl) hS hfull
    hA hR hA' hR' law hc
  refine ⟨K,hK,hl,?_⟩
  filter_upwards [hfull] with b hb
  let i : ↥S := ⟨b,hb⟩
  exact ⟨V i,Y i,(hY i).1,(hY i).2.1,hk i⟩

theorem marks_transfer {Q : Measure (Ω × State)} [IsProbabilityMeasure Q]
    (hq : Q.map Prod.fst = P) {E : Stable.MarkedPRM α (extended Q) (joined Q F)}
    (he : E.N = D.N ∘ outcome Q) (hc : ∀ A, E.count A = D.count A ∘ outcome Q)
    {A : Set (AllMarks α)} {T : Set (Couple.JumpIndex → ℝ)}
    (h : allMarks D ⁻¹' A =ᵐ[P] Couple.jumpCode D ⁻¹' T) :
    allMarks E ⁻¹' A =ᵐ[extended Q] Couple.jumpCode E ⁻¹' T := by
  have hm : allMarks E = allMarks D ∘ outcome Q := by
    funext z
    exact Prod.ext (congrFun he z) (funext fun a => congrFun (hc a) z)
  have hg : Couple.jumpCode E = Couple.jumpCode D ∘ outcome Q := by
    funext z i
    exact congrArg (fun n : ℕ => (n:ℝ)) (congrFun (hc (Couple.jumpCell α i)) z)
  rw [hm,hg]
  exact (preserves hq).quasiMeasurePreserving.ae h

theorem jump_full (hL : Measurable[F 0] L) (hξ : Measurable ξ)
    (h : Shift.JumpEvolution D γ (ξ ∘ L) X v) :
    ∃ K : Kernel B (Full (AllMarks α)), IsMarkovKernel K ∧
      HasCondDistrib (full X v (allMarks D)) L K P ∧
      ∀ᵐ b ∂P.map L, let Q := Mark.fibre D v L b;
        let u := display (Prod.fst ∘ added Q);
        ∃ (E : Stable.MarkedPRM α (extended Q) (joined Q F)) (Y : Paths.Process (Extension Q)),
          E.N = D.N ∘ outcome Q ∧ (∀ A, E.count A = D.count A ∘ outcome Q) ∧
          Shift.JumpStart E γ (fun _ => ξ b) Y u ∧ Identifies (extended Q) u Y ∧
          (extended Q).map (full Y u (allMarks E)) = K b := by
  obtain ⟨S,hS,hfull,hg⟩ := full_set (Mark.initial_jump hL hξ h)
  let Q := fun i : ↥S => Mark.fibre D v L i.val
  let M := fun i : ↥S => extended (Q i)
  let u := fun i : ↥S => display (Prod.fst ∘ added (Q i))
  have hw (i : ↥S) : Mark.JumpOutput D γ v L i.val (ξ i.val) := hg i
  unfold Mark.JumpOutput at hw
  try dsimp only at hw
  choose E Y hY using hw
  have hs (i : ↥S) : Shift.JumpStart (E i) γ (fun _ => ξ i.val) (Y i) (u i) :=
    (hY i).2.2.1
  let A := full X v (allMarks D)
  let A' := fun i : ↥S => full (Y i) (u i) (allMarks (E i))
  let R := Mark.marks D v
  let R' := fun i : ↥S => Mark.marks (E i) (u i)
  have hA : Measurable A := meas_full h.paths (jump_local h) (meas_allMarks D)
  have hA' (i) : Measurable (A' i) :=
    meas_full (hs i).1.paths (jump_local (hs i).1) (meas_allMarks (E i))
  have hR : Measurable R :=
    (path_meas h.paths.predictable (limit_rep h.paths.predictable (jump_local h))).prodMk
      (Couple.measurable_jumpCode D)
  have hR' (i) : Measurable (R' i) :=
    (path_meas (hs i).1.paths.predictable
      (limit_rep (hs i).1.paths.predictable (jump_local (hs i).1))).prodMk
        (Couple.measurable_jumpCode (E i))
  have law (i : ↥S) : (M i).map (R' i) = condDistrib R L P i.val :=
    (hY i).2.2.2.2.2.2
  have hrep : Represents P A R :=
    represents_full h.paths (jump_local h) (allMarks D) (Couple.jumpCode D)
  have hrep' (i) : Represents (M i) (A' i) (R' i) :=
    represents_full (hs i).1.paths (jump_local (hs i).1) (allMarks (E i)) (Couple.jumpCode (E i))
  have hc : (inferInstance : MeasurableSpace (Full (AllMarks α))) ≤
      compared P A R (Δ:=fun i : ↥S => Extension (Q i))
        (m':=fun i => inferInstanceAs (MeasurableSpace (Extension (Q i)))) M A' R' := by
    refine compare_full hrep hrep' ?_
    intro U hU
    obtain ⟨T,hT,ht⟩ := marks_event D hU
    exact ⟨T,hT,ht,fun i => marks_transfer (Q:=Q i)
      (Mark.first_law P _) (hY i).1 (hY i).2.1 ht⟩
  obtain ⟨K,hK,hl,hk⟩ := assemble (hL.mono (F.le _) le_rfl) hS hfull
    hA hR hA' hR' law hc
  refine ⟨K,hK,hl,?_⟩
  filter_upwards [hfull] with b hb
  let i : ↥S := ⟨b,hb⟩
  exact ⟨E i,Y i,(hY i).1,(hY i).2.1,hs i,(hY i).2.2.2.1,hk i⟩

end Decode
end SHEUnified.Group11.Fibre
