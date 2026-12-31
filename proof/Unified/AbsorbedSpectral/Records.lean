import Unified.AbsorbedSpectral.Polish

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (density code Code)
open Local17 Local17.Physical
universe v

def profileCode (p : Profile) : Code := code (density (read p))

theorem profileCode_cont : Continuous profileCode := by
  rw [continuous_iff_seqContinuous]
  intro q p hp
  letI := Theory06.Vague.density_finite (read_pos p)
  exact (Theory06.Vague.code_vague (fun n => Theory06.Vague.density_finite (read_pos (q n)))).mpr
    (Theory06.Vague.local_vague (fun n => read_pos (q n)) (read_pos p) (profile_local hp))

theorem profileCode_inj : Function.Injective profileCode := by
  intro p q h
  letI := Theory06.Vague.density_finite (read_pos p)
  letI := Theory06.Vague.density_finite (read_pos q)
  have he : density (read p) = density (read q) := Theory06.Vague.code_inj h
  have ha := (withDensity_eq_iff_of_sigmaFinite
    (read_pos p).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (read_pos q).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp he
  have h' : read p =ᵐ[volume] read q := by
    filter_upwards [ha,(read_pos p).2,(read_pos q).2] with x hx hp hq
    exact (ENNReal.ofReal_eq_ofReal_iff hp hq).mp hx
  apply Subtype.ext
  funext n
  have h'' : read p =ᵐ[bandMeasure n] read q := ae_restrict_of_ae h'
  exact Lp.ext ((read_cut p n).trans (h''.trans (read_cut q n).symm))

theorem profileCode_embedding : MeasurableEmbedding profileCode :=
  profileCode_cont.measurableEmbedding profileCode_inj

theorem finiteCode_meas : Measurable (fun μ : FM => code (μ : Measure ℝ)) := by
  apply Measurable.of_eval
  intro j
  exact (SHEClosed.Conditional.pairing_measurable j.val.toBoundedContinuousFunction)

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  [F.IsComplete P] {r : ℝ≥0}

theorem meas_past_of_ae {E : Type*} [MeasurableSpace E] {x z : Ω → E}
    (hz : Measurable[F r] z) (he : x =ᵐ[P] z) : Measurable[F r] x := by
  intro B hB
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hz hB)
    (he.mono fun a ha => by simp [ha])

theorem profile_meas_past {x : Ω → Profile} {z : Ω → FM}
    (hz : Measurable[F r] z) (he : ∀ᵐ a ∂P, density (read (x a)) = (z a : Measure ℝ)) :
    Measurable[F r] x := by
  intro B hB
  have hm : Measurable[F r] (profileCode ∘ x) := meas_past_of_ae
    (finiteCode_meas.comp hz) (he.mono fun a ha => congrArg Theory06.Vague.code ha)
  have eq : x ⁻¹' B = (profileCode ∘ x) ⁻¹' (profileCode '' B) := by
    ext a
    simp only [mem_preimage,Function.comp_apply,mem_image]
    exact ⟨fun ha => ⟨x a,ha,rfl⟩,fun ⟨b,hb,eq⟩ => (profileCode_inj eq) ▸ hb⟩
  rw [eq]
  exact hm (profileCode_embedding.measurableSet_image' hB)

attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ k s L : ℝ}

def GlobalRecords (k s : ℝ) (w : RawPair.{v} i γ) (Q : ProbabilityMeasure Slice) : Prop :=
  ∃ x : w.Ω → Slice, Measurable x ∧ w.P.map x = (Q : Measure Slice) ∧
    ∀ᵐ a ∂w.P,
      density (read (x a).1.1) = (zoomed k s w.X a : Measure ℝ) ∧
      density (read (x a).1.2) = (zoomed k s w.U a : Measure ℝ) ∧
      (x a).2.1 = moment (zoomed k s w.X a) 128 ∧
      (x a).2.2 = moment (zoomed k s w.U a) 128

theorem GlobalRecords.past (w : RawPair.{v} i γ) {Q : ProbabilityMeasure Slice}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (h : GlobalRecords k s w Q) :
    RawRecords k s w Q := by
  obtain ⟨x,mx,map,ha⟩ := h
  obtain ⟨a,b⟩ := w.adapted
  have mx1 : Measurable[w.F s.toNNReal] (zoomed k s w.X) :=
    (focus_meas _ _ _).comp (a _)
  have mx2 : Measurable[w.F s.toNNReal] (zoomed k s w.U) :=
    (focus_meas _ _ _).comp (b _)
  refine ⟨x,?_,map,ha⟩
  have x1 := profile_meas_past mx1 (ha.mono fun _ h => h.1)
  have x2 := profile_meas_past mx2 (ha.mono fun _ h => h.2.1)
  have y1 := meas_past_of_ae ((moment_meas (by norm_num : (0:ℝ) < 128)).comp mx1)
    (ha.mono fun _ h => h.2.2.1)
  have y2 := meas_past_of_ae ((moment_meas (by norm_num : (0:ℝ) < 128)).comp mx2)
    (ha.mono fun _ h => h.2.2.2)
  exact (x1.prodMk x2).prodMk (y1.prodMk y2)

theorem records_to_raw (w : Pair.{v} i γ L) {Q : ProbabilityMeasure Slice}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (h : records k s w Q) :
    RawRecords k s (RawPair.ofPair w) Q :=
  GlobalRecords.past _ hg h

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.GlobalRecords.past
#print axioms Unified.AbsorbedSpectral.records_to_raw
