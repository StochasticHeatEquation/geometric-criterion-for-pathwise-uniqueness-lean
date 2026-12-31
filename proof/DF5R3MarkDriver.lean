import DF5R3MarkLift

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
    {α : Index} (D : MarkedPRM α P F)

variable [F.IsComplete P] [F.IsRightContinuous]
variable {κ : Kernel Ω Duo} [IsMarkovKernel κ]

theorem stable_driver₂ (hk : Causal₂ F κ) :
    Limit.stable (driver₂M D hk) =ᵐ[extended₂ (P.compProd κ)]
      Limit.stable D ∘ outcome₂ (P.compProd κ) := by
  let E := driver₂M D hk
  let f := outcome₂ (P.compProd κ)
  have hf := preserves₂ (first_law₂ P κ)
  have ha (t) : @Measurable (Extension₂ (P.compProd κ)) Ω
      (joined₂ (P.compProd κ) F t) (F t) f :=
    Measurable.of_comap_le (embed_past₂ _ F t)
  have he (A) : (fun z => D.count A (f z)) =ᵐ[extended₂ (P.compProd κ)] E.count A :=
    EventuallyEq.rfl
  have h (q : ℕ) : ∀ᵐ z ∂extended₂ (P.compProd κ), Limit.stable E z q = Limit.stable D (f z) q := by
    cases hq : Encodable.decode (α:=ℕ × Node) q with
    | none => exact ae_of_all _ (fun z => by simp only [Limit.stable,coordinates,hq])
    | some p =>
      obtain ⟨i,c⟩ := p
      by_cases hc : 2 ≤ c.1
      · have hi := (stable_rect D i c hc).choose_spec
        have hj := (stable_rect E i c hc).choose_spec
        have hp := Couple.compensated_lift hf ha he hi
        filter_upwards [hj.unique hp] with z hz
        simp only [Limit.stable,coordinates,hq,ite_eq_left hc,dite_eq_left hc]
        exact hz (stop i c)
      exact ae_of_all _ (fun z => by simp only [Limit.stable,coordinates,hq,if_neg hc,dif_neg hc])
  exact (ae_all_iff.mpr h).mono fun _ hz => funext hz


abbrev Echo (E : Type*) := (Space × E) × Space

def echo {E : Type*} (g : Ω → E) (Z : Ω → Duo) (ω : Ω) := (((Z ω).1.1,g ω),(Z ω).2)

theorem mix_driver₂ {L : Ω → B} {Z : Ω → Duo} (hL : Measurable[F 0] L)
    (hz : Measurable Z) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {g : Ω → E} (hg : Measurable[Mark.counts D] g) :
    ∀ᵐ b ∂P.map L, let Q := P.compProd (draw₂ D L Z b);
      (extended₂ Q).map (echo (g ∘ outcome₂ Q) (added₂ Q)) =
        condDistrib (echo g Z) L P b := by
  let read : View (Mark.counts D) → E := fun ω => g ω
  have hread : Measurable read := fun _ hs => hg hs
  let f : View (Mark.counts D) × Duo → Echo E := fun p => ((p.2.1.1,read p.1),p.2.2)
  have hm : Measurable f :=
    (measurable_snd.fst.fst.prodMk (hread.comp measurable_fst)).prodMk measurable_snd.snd
  have h := mix₂ (hL.mono (F.le _) le_rfl) (observe_counts D) (counts_indep D hL) hz hm
  filter_upwards [h] with b hb
  let Q := P.compProd (draw₂ D L Z b)
  have hg' := hg.mono (counts_le D) le_rfl
  have h₁ : Measurable (echo (g ∘ outcome₂ Q) (added₂ Q)) :=
    ((meas_added₂ Q).fst.fst.prodMk (hg'.comp (meas_outcome₂ Q))).prodMk (meas_added₂ Q).snd
  have h₂ : Measurable (fun p : Ω × Duo => ((p.2.1.1,g p.1),p.2.2)) :=
    (measurable_snd.fst.fst.prodMk (hg'.comp measurable_fst)).prodMk measurable_snd.snd
  refine Eq.trans (b:=Q.map (fun p => ((p.2.1.1,g p.1),p.2.2))) ?_ hb
  ext s hs
  rw [Measure.map_apply h₁ hs,Measure.map_apply h₂ hs]
  rfl


end Lifting

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.Lifting.stable_driver₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.stable_driver₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.mix_driver₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.mix_driver₂
