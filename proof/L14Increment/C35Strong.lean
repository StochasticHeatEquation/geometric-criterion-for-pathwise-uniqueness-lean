import L14Increment.C35Slab
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

variable {g : Sample} {w : ℕ → Sample} {s : ℕ → ℕ}

def line (e : Space) := Limit.slices (display (id : Space → Space)) e

theorem line_valid (e : Space) : Valid (line e) :=
  display_valid (hZ:=measurable_id) le_rfl e

theorem line_encode (e : Space) : encode (line e) = e :=
  congrFun (path_display (hZ:=measurable_id) le_rfl) e

theorem read_eq (h : Valid g) (t : ℝ≥0) :
    PathSpace.value (PathSpace.read (encode g)) =ᵐ[Clock.spaceTime t] valR g := by
  obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
  apply ae_mono (show Clock.spaceTime t ≤ Clock.spaceTime n from sub_strip hn)
  refine (first (encode g) n).symm.trans ?_
  have eq : encode g = (⟨embed h,g,h,rfl⟩ : Space) := by classical exact dite_eq_left h
  rw [eq]
  exact (h.one n).coeFn_toLp

structure Strong (w : ℕ → Sample) (g : Sample) : Prop where
  stage : ∀ k, Valid (w k)
  target : Valid g
  limit : Tendsto (fun k => encode (w k)) atTop (𝓝 (encode g))

theorem Strong.comp (h : Strong w g) (hs : StrictMono s) :
    Strong (fun k => w (s k)) g :=
  ⟨fun k => h.stage (s k),h.target,h.limit.comp hs.tendsto_atTop⟩

theorem Strong.norm_limit (h : Strong w g) (t : ℝ≥0)
    (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
    Tendsto (fun k => eLpNorm (valR (w k) - valR g) p (Clock.spaceTime t)) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
  have le : Clock.spaceTime t ≤ Clock.spaceTime n := sub_strip hn
  have aux : Tendsto (fun k => eLpNorm
      (PathSpace.value (PathSpace.read (encode (w k))) -
        PathSpace.value (PathSpace.read (encode g))) p (Clock.spaceTime t)) atTop (𝓝 0) := by
    rcases hp with rfl|rfl
    · exact (norm_tends (coord_cont n).fst (fun z => first z n) (encode g) le).comp h.limit
    · exact (norm_tends (coord_cont n).snd (fun z => PathSpace.next z n) (encode g) le).comp h.limit
  exact aux.congr' (.of_forall fun k =>
    eLpNorm_congr_ae ((read_eq (h.stage k) t).sub (read_eq h.target t)))

theorem Strong.lp (h : Strong w g) (t : ℝ≥0) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2) (hw : ∀ k, MemLp (valR (w k)) p (Clock.spaceTime t))
    (hg : MemLp (valR g) p (Clock.spaceTime t)) :
    Tendsto (fun k => (hw k).toLp _) atTop (𝓝 (hg.toLp _)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ _).mpr
  refine (h.norm_limit t p hp).congr' (.of_forall fun k => ?_)
  exact eLpNorm_congr_ae ((hw k).coeFn_toLp.symm.sub (EventuallyEq.rfl))

theorem Strong.mass_limit (h : Strong w g) (t : ℝ≥0) :
    Tendsto (fun k => ∫ z, L14Amplitude.mass (valN (w k) z) ∂slab t)
      atTop (𝓝 (∫ z, L14Amplitude.mass (valN g z) ∂slab t)) := by
  have a := h.lp t (Or.inl rfl) (fun k => one (h.stage k) t) (one h.target t)
  have b := h.lp t (Or.inr rfl) (fun k => two (h.stage k) t) (two h.target t)
  rw [mass_eq h.target]
  exact (a.norm.add (b.norm.pow 2)).congr' (.of_forall fun k => (mass_eq (h.stage k) t).symm)

def SpaceAE (w : ℕ → Sample) (g : Sample) (T : ℝ≥0) : Prop :=
  ∀ᵐ p ∂Clock.spaceTime T, Tendsto (fun n => valR (w n) p) atTop (𝓝 (valR g p))

theorem Strong.point_subseq (h : Strong w g) (T : ℝ≥0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ SpaceAE (fun n => w (s n)) g T := by
  have hm : TendstoInMeasure (Clock.spaceTime T) (fun n => valR (w n)) atTop (valR g) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (h.norm_limit T 1 (Or.inl rfl))
  exact hm.exists_seq_tendsto_ae

theorem Strong.energy (h : Strong w g) {T t : ℝ≥0}
    (hp : SpaceAE w g T) (ht : t ≤ T) :
    Energy (slab t) (fun k => valN (w k)) (valN g) := by
  refine ⟨fun k => valN_meas (h.stage k),valN_meas h.target,
    fun k => mass_int (h.stage k) t,mass_int h.target t,?_,h.mass_limit t⟩
  have le : Clock.spaceTime t ≤ Clock.spaceTime T :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
      (NNReal.coe_le_coe.mpr ht)) le_rfl) le_rfl
  have hp' := (clock_preserves t).quasiMeasurePreserving.ae (ae_mono le hp)
  filter_upwards [hp'] with z hz
  simpa only [valN, valR, PathSpace.value, Prod.map_fst, Prod.map_snd,
    Real.toNNReal_coe,id_eq] using hz

end TimeRead
end SHEUnified.L14Increment
