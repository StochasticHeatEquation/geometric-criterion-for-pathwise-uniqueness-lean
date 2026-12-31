import L13PicardLocal
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

theorem Driven.switch {C : Integral P F T} (hv : Driven C D A b v d)
    (hc : ScalarAdapted C) (ha : ScalarAdapted B) (hb : Multiplier F D b L)
    (hz : Group16Stop.FieldL2 P F T z) (he : Change P T D d' d z) :
    ∃ u, Driven B D A b u d' := by
  have hw := Past.field_maps C A b v hb hv.1 hc
  obtain ⟨u,hu,hg⟩ := Picard.local_fixed_point B ha A hb (Picard.add_mem (hv.1.sub hw) hz)
  refine ⟨u,hu,?_⟩
  filter_upwards [hv.2,hg,he,Past.field_eq C A b v hb hv.1,Past.field_eq B A b u hb hu]
    with ω hv' hg' he' h₁ h₂
  have hm := ae_mono (strip_le T D)
  filter_upwards [hv',hg'.filter_mono hm,he',h₁.filter_mono hm,h₂.filter_mono hm]
    with p hp hq hr hs ht
  change slice u ω p = slice v ω p - slice (Past.field C A b v) ω p + slice z ω p +
    slice (Past.field B A b u) ω p at hq
  rw [hq,hp,← hr,hs,ht]
  ring

theorem Driven.replace {C : Integral P F T} (hv : Driven C D A b v d)
    (hc : ScalarAdapted C) (ha : ScalarAdapted B) (hb : Multiplier F D b L) :
    ∃ u, Driven B D A b u d := by
  refine hv.switch hc ha hb (zero_field P F T) ?_
  exact ae_of_all _ fun _ => ae_of_all _ fun _ => sub_self _

theorem Driven.approximate (hv : Driven B D A b v (fun ω p => d ω p + raw hδ I ω p))
    (ha : ScalarAdapted B) (hb : Multiplier F D b L) :
    ∃ U : ℕ → ScalarField Ω, Family B D A b d hδ I v U := by
  have he (k : ℕ) :
      Change P T D (fun ω p => d ω p + spread hδ k I ω p)
        (fun ω p => d ω p + raw hδ I ω p) (discrepancy hδ I k) := by
    filter_upwards with ω
    filter_upwards [(Spread.at_positive (u:=spread hδ k I ω) T).filter_mono (ae_mono (strip_le T D)),
      (Spread.at_positive (u:=raw hδ I ω) T).filter_mono (ae_mono (strip_le T D))] with p hh he
    simp only [slice,discrepancy,Pi.sub_apply,smooth,base,hh,he,add_sub_add_left_eq_sub]
  choose U hU using fun k => hv.switch ha ha hb (discrepancy_mem P T hδ I k) (he k)
  exact ⟨U,hv,hU⟩

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Driven.switch
#print axioms OrderChain.StabilityB.Driven.approximate
