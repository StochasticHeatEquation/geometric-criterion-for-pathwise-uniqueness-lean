import SHEUnified.ZoomHitEvent
import SHEUnified.ZoomAccessEvent
import Unified.Theory08.ActualUnitMany

/-! Pull the uniform mass bound back to physical time 1-b before using the
short final interval. The two factors of the bind refer to the same law. -/
open MeasureTheory ProbabilityTheory Set Unified Unified.Local17
open Unified.Local17.Physical
open scoped ENNReal NNReal

namespace SHEUnified.ZoomHits
universe v

theorem event_access {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K (powerIndex α γ) b := by
  letI : ∀ t, IsMarkovKernel (K t) := ZoomAccess.actual_markov actual
  intro b hb L hl ne π n g smooth compact δ hd
  have ne' : (Local18.box L).Nonempty := by
    obtain ⟨ν,hν⟩ := ne
    exact ⟨ν.val,hν.2,hν.1⟩
  obtain ⟨_,_,mo,_,_,p,hp,lower⟩ := ZoomAccess.zoom_access_event actual hb hl ne'
    π.val π.property g (fun i => ⟨smooth i,compact i⟩) δ hd (fun _ => δ) (fun _ => hd)
  refine ⟨p,hp,fun ν hν => ?_⟩
  have h := lower ν.val ⟨hν.2,hν.1⟩
  rw [full, Kernel.map_apply _ (focus_meas _ _ _), Measure.map_apply (focus_meas _ _ _) mo] at h
  exact h

theorem many_lower {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ)
    (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hl : 0 < L) (ne : (lateBox L).Nonempty) :
    ∃ d : ℝ, 0 < d ∧ (∀ μ ∈ lateBox L, d ≤ H K m μ) ∧
      d ≤ sInf (H K m '' lateBox L) ∧ d ≤ ⨅ μ : ↥(lateBox L), H K m μ.val := by
  obtain ⟨d,hd,h,inf⟩ := Theory08.actual_unit_many_witness actual rfl (event_access actual)
    m hm L hl
  letI : Nonempty ↥(lateBox L) := ne.to_subtype
  exact ⟨d,hd,h,inf ne,le_ciInf (fun μ => h μ.val μ.property)⟩

theorem many_infimum {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ)
    (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hl : 0 < L) (ne : (Local18.box L).Nonempty) :
    0 < ⨅ μ : ↥(Local18.box L), H K m μ.val := by
  rw [← Theory08.AtomicAccess.box_eq] at ne ⊢
  obtain ⟨_,hd,_,_,bound⟩ := many_lower actual m hm L hl ne
  exact hd.trans_le bound

end SHEUnified.ZoomHits
