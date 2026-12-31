import Group12.Assembly

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v
variable {K J : Law} {α γ ρ σ b k : ℝ} {F H : FM → ℝ} {G I : Measure ℝ → ℝ}

/-- Two-sided estimates on a single scalar probe at every small scale
already force the same exponent, without comparing eigenfunctions. -/
theorem Common.probe_exponent_le (r : Common K k b ρ F)
    (s : Common K k b σ H) : σ ≤ ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨l,_,hl,_,lo⟩,_⟩ := r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,u,_,_,hi⟩,_⟩ := s
  by_contra! lt
  have hd := sub_pos.mpr lt
  let f := fun x : ℝ => u * x ^ (σ-ρ)
  have hf : ContinuousAt f 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hd.le))
  have hzero : f 0 < l := by
    simpa only [f, Real.zero_rpow hd.ne', mul_zero] using hl
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < l :=
    (hf.eventually (gt_mem_nhds hzero)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,h1,hlt⟩ := (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1 ∧ f x < l by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      small] with x h z hz using ⟨h,z,hz⟩).exists
  have t := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hx ρ)
  dsimp only [f] at t
  rw [mul_assoc,← Real.rpow_add hx,sub_add_cancel] at t
  exact (not_lt_of_ge ((lo x ⟨hx,h1.le⟩).1.trans (hi x ⟨hx,h1.le⟩).2)) t

/-- This uniqueness statement applies equally to witnesses returned by the
increment route and by the physical survival route. -/
theorem PaperWitness.kernel_exponent (r : PaperWitness.{v} α γ K ρ F G)
    (s : PaperWitness.{v} α γ J σ H I) : K = J ∧ ρ = σ := by
  have ex : ∃ L, actualLaw.{v} L α γ := by
    rcases r.1 with ⟨h,rfl,_,_⟩ | ⟨a,h,rfl,_,_⟩
    · exact ⟨_,ordered_actual.{v} (i := none) h⟩
    · exact ⟨_,ordered_actual.{v} (i := some a) h⟩
  obtain ⟨L,law⟩ := ex
  have e : K = J := (r.2.1 _ law).symm.trans (s.2.1 _ law)
  subst J
  exact ⟨rfl,le_antisymm (s.2.2.2.1.probe_exponent_le r.2.2.2.1)
    (r.2.2.2.1.probe_exponent_le s.2.2.2.1)⟩

end SHEUnified.Group12
end
#check @SHEUnified.Group12.Common.probe_exponent_le
#print axioms SHEUnified.Group12.Common.probe_exponent_le
#check @SHEUnified.Group12.PaperWitness.kernel_exponent
#print axioms SHEUnified.Group12.PaperWitness.kernel_exponent
