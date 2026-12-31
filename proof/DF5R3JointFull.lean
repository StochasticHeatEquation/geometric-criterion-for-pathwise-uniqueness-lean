import DF5R3JointJump
import DF5R3JointWhite

/-! A joint conditional kernel for the entire pair of paths, both space-time
classes and the common driver on its full product sigma field. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Decode Lifting

abbrev PairFull (U : Type*) := Full U × Full U

def pack {Ω U : Type*} (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (g : Ω → U)
    (ω : Ω) : PairFull U := (full X u g ω,full Y v g ω)

def sndRecord {E : Type*} (r : Echo E) : Space × E := (r.2,r.1.2)

section
variable {Ω B U E : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace U] [MeasurableSpace E] {P : Measure Ω}
    {S : Set B} {Λ : ↥S → Type*} [m' : ∀ i, MeasurableSpace (Λ i)]
    {Q : ∀ i, Measure (Λ i)} {A : Ω → PairFull U} {R : Ω → Echo E}
    {A' : ∀ i, Λ i → PairFull U} {R' : ∀ i, Λ i → Echo E}

theorem two_compared
    (h₁ : (inferInstance : MeasurableSpace (Full U)) ≤
      compared P (Prod.fst ∘ A) (Prod.fst ∘ R) Q
        (fun i => Prod.fst ∘ A' i) (fun i => Prod.fst ∘ R' i))
    (h₂ : (inferInstance : MeasurableSpace (Full U)) ≤
      compared P (Prod.snd ∘ A) (sndRecord ∘ R) Q
        (fun i => Prod.snd ∘ A' i) (fun i => sndRecord ∘ R' i)) :
    (inferInstance : MeasurableSpace (PairFull U)) ≤ compared P A R Q A' R' := by
  let H := compared P A R Q A' R'
  have hx : Measurable[H] (Prod.fst : PairFull U → Full U) := by
    intro s hs
    obtain ⟨T,hT,e,g⟩ := h₁ s hs
    exact ⟨Prod.fst ⁻¹' T,hT.preimage measurable_fst,e,g⟩
  have hy : Measurable[H] (Prod.snd : PairFull U → Full U) := by
    intro s hs
    obtain ⟨T,hT,e,g⟩ := h₂ s hs
    have hm : Measurable (sndRecord (E:=E)) := measurable_snd.prodMk measurable_fst.snd
    exact ⟨sndRecord ⁻¹' T,hT.preimage hm,e,g⟩
  exact fun _ hs => (hx.prodMk hy) hs
end

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ} {L : Ω → B}
    {ξ η : B → FiniteMeasure ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem white_pair_full (hL : Measurable[F 0] L) (hξ : Measurable ξ) (hη : Measurable η)
    (hx : Shift.WhiteEvolution W γ (ξ ∘ L) X u)
    (hy : Shift.WhiteEvolution W γ (η ∘ L) Y v) :
    ∃ K : Kernel B (PairFull AllWhite), IsMarkovKernel K ∧
      HasCondDistrib (pack X Y u v (allWhite W)) L K P ∧
      ∀ᵐ b ∂P.map L, let ν := duoLaw (whiteDuo W u v) L P b;
        ∃ (V : WhiteNoise (law₂ ν) (filt₂ ν)) (X' Y' : Paths.Process (Samples₂ ν)),
          Shift.WhiteStart V γ (fun _ => ξ b) X' (leftField ν) ∧
          Shift.WhiteStart V γ (fun _ => η b) Y' (rightField ν) ∧
          (law₂ ν).map (pack X' Y' (leftField ν) (rightField ν) (allWhite V)) = K b := by
  obtain ⟨S,hS,hfull,hg⟩ := full_set (conditional_white_pair hL hξ hη hx hy)
  let ν := fun i : ↥S => duoLaw (whiteDuo W u v) L P i.val
  let M := fun i : ↥S => law₂ (ν i)
  have hw (i : ↥S) : WhitePairOutput γ (ξ i.val) (η i.val) (ν i) := hg i
  unfold WhitePairOutput at hw
  choose V X' Y' hY using hw
  let a := fun i : ↥S => leftField (ν i)
  let c := fun i : ↥S => rightField (ν i)
  have x (i) : Shift.WhiteEvolution (V i) γ (fun _ => ξ i.val) (X' i) (a i) := (hY i).1.1
  have y (i) : Shift.WhiteEvolution (V i) γ (fun _ => η i.val) (Y' i) (c i) := (hY i).2.1.1
  let A := pack X Y u v (allWhite W)
  let A' := fun i : ↥S => pack (X' i) (Y' i) (a i) (c i) (allWhite (V i))
  let R := whiteDuo W u v
  let R' := fun i : ↥S => whiteDuo (V i) (a i) (c i)
  have hA : Measurable A :=
    (meas_full hx.paths (white_local hx) (meas_allWhite W)).prodMk
      (meas_full hy.paths (white_local hy) (meas_allWhite W))
  have hA' (i) : Measurable (A' i) :=
    (meas_full (x i).paths (white_local (x i)) (meas_allWhite (V i))).prodMk
      (meas_full (y i).paths (white_local (y i)) (meas_allWhite (V i)))
  have hR : Measurable R :=
    (white_pair_meas W hx.paths.predictable (white_local hx)).prodMk
      (white_pair_meas W hy.paths.predictable (white_local hy)).fst
  have hR' (i) : Measurable (R' i) :=
    (white_pair_meas (V i) (x i).paths.predictable (white_local (x i))).prodMk
      (white_pair_meas (V i) (y i).paths.predictable (white_local (y i))).fst
  have law (i : ↥S) : (M i).map (R' i) = condDistrib R L P i.val := (hY i).2.2
  have hx₀ : Represents P (Prod.fst ∘ A) (Prod.fst ∘ R) :=
    represents_full hx.paths (white_local hx) (allWhite W) (Limit.white W)
  have hy₀ : Represents P (Prod.snd ∘ A) (sndRecord ∘ R) :=
    represents_full hy.paths (white_local hy) (allWhite W) (Limit.white W)
  have hx' (i) : Represents (M i) (Prod.fst ∘ A' i) (Prod.fst ∘ R' i) :=
    represents_full (x i).paths (white_local (x i)) (allWhite (V i)) (Limit.white (V i))
  have hy' (i) : Represents (M i) (Prod.snd ∘ A' i) (sndRecord ∘ R' i) :=
    represents_full (y i).paths (white_local (y i)) (allWhite (V i)) (Limit.white (V i))
  obtain ⟨d,hd,he⟩ := white_read W hx.paths.predictable (white_local hx)
  have hc : (inferInstance : MeasurableSpace (PairFull AllWhite)) ≤
      compared P A R (Δ:=fun i : ↥S => Samples₂ (ν i))
        (m':=fun i => inferInstanceAs (MeasurableSpace (Samples₂ (ν i)))) M A' R' := by
    refine two_compared (compare_full hx₀ hx' ?_) (compare_full hy₀ hy' ?_)
    all_goals
      intro U hU
      obtain ⟨T,hT,ht,ht'⟩ := white_event W he hU
      exact ⟨d ⁻¹' T,hT.preimage hd,ht,
        fun i => white_event_transfer W (V i) hd he hU hT ht'⟩
  obtain ⟨K,hK,hl,hk⟩ := assemble (hL.mono (F.le _) le_rfl) hS hfull
    hA hR hA' hR' law hc
  refine ⟨K,hK,hl,?_⟩
  filter_upwards [hfull] with b hb
  let i : ↥S := ⟨b,hb⟩
  exact ⟨V i,X' i,Y' i,(hY i).1,(hY i).2.1,hk i⟩

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.two_compared
#print axioms SHEUnified.Group11.Fibre.DF5.two_compared
#check @SHEUnified.Group11.Fibre.DF5.white_pair_full
#print axioms SHEUnified.Group11.Fibre.DF5.white_pair_full
