import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace Unified.Group07

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def prefixSpace (e : HilbertBasis ℕ ℝ H) (m : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (e '' Iio m)

instance prefixSpace_finite (e : HilbertBasis ℕ ℝ H) (m : ℕ) :
    FiniteDimensional ℝ (prefixSpace e m) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Iio m).image e)

def basisTail (e : HilbertBasis ℕ ℝ H) (m : ℕ) : H →L[ℝ] H :=
  (prefixSpace e m)ᗮ.starProjection

theorem basisTail_apply (e : HilbertBasis ℕ ℝ H) (m : ℕ) (x : H) :
    basisTail e m x = x - (prefixSpace e m).starProjection x :=
  Submodule.starProjection_orthogonal_val x

theorem basisTail_contract (e : HilbertBasis ℕ ℝ H) (m : ℕ) (x : H) :
    ‖basisTail e m x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ _

theorem basisTail_strong (e : HilbertBasis ℕ ℝ H) (x : H) :
    Tendsto (fun m => basisTail e m x) atTop (𝓝 0) := by
  have hmono : Monotone (prefixSpace e) := fun _ _ h =>
    Submodule.span_mono (image_mono (Iio_subset_Iio h))
  have hspan : Submodule.span ℝ (range e) ≤ ⨆ m, prefixSpace e m := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (le_iSup (prefixSpace e) (i+1)) (Submodule.subset_span ⟨i,Nat.lt_succ_self i,rfl⟩)
  have dense : ⊤ ≤ (⨆ m, prefixSpace e m).topologicalClosure :=
    e.dense_span.ge.trans (Submodule.topologicalClosure_mono hspan)
  have hp := Submodule.starProjection_tendsto_self (prefixSpace e) hmono x dense
  simp_rw [basisTail_apply]
  simpa only [sub_self] using (tendsto_const_nhds (x:=x)).sub hp

/-- Use a finite cover only to control a compact set, keeping the prescribed basis. -/
theorem compact_contractions {K : Set H} (hk : IsCompact K) (A : ℕ → H →L[ℝ] H)
    (contract : ∀ m x, ‖A m x‖ ≤ ‖x‖)
    (strong : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m in atTop, ∀ x ∈ K, ‖A m x‖ ≤ d := by
  have hp := half_pos hd
  obtain ⟨s,_,hf,hs⟩ := hk.finite_cover_balls hp
  have event : ∀ᶠ m in atTop, ∀ y ∈ s, ‖A m y‖ < d/2 := by
    refine (eventually_all_finite hf).mpr fun y _ => ?_
    exact (strong y).norm.eventually (gt_mem_nhds (by simpa using hp))
  filter_upwards [event] with m hm x hx
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hx)
  have hdist : ‖x-y‖ < d/2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hy'
  have dxy := (contract m (x-y)).trans_lt hdist
  rw [map_sub] at dxy
  have htri := norm_add_le (A m x - A m y) (A m y)
  rw [sub_add_cancel] at htri
  linarith [hm y hy]

end Unified.Group07

#check Unified.Group07.basisTail_apply
#print axioms Unified.Group07.basisTail_apply
#check Unified.Group07.basisTail_contract
#print axioms Unified.Group07.basisTail_contract
#check Unified.Group07.basisTail_strong
#print axioms Unified.Group07.basisTail_strong
#check Unified.Group07.compact_contractions
#print axioms Unified.Group07.compact_contractions
