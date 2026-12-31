import Actual.EmissionNorm
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open Driven Stable SheTheorem
variable {d : ℝ} {p : ℝ≥0∞} {M : Tape}

theorem forcing_lp (b : Absorption.Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d)
    (T : ℝ≥0) (hM : Sparse M) (u : Profile) (hp : p = 1 ∨ p = 2) :
    MemLp (fun z : Plane => forcing b μ d M u z.1 z.2) p (Clock.spaceTime T) := by
  obtain ⟨s,hs⟩ := hM
  let b' (a : Point) := ((Ioi (0:ℝ≥0)).indicator (fun _ => strength b u a) a.1)
  let K (a : Point) (z : Plane) := (M : Measure Point).real {a} *
    (heatKernel (z.1-a.1) (z.2-a.2.1) * b' a)
  have hi (a : Point) : MemLp (K a) p (Clock.spaceTime T) :=
    ((point_lp a.1 T a.2.1 hp).mul_const (b' a)).const_mul ((M : Measure Point).real {a})
  have he : (fun z : Plane => shot (M : Measure Point) (strength b u) z.1 z.2) =
      fun z => ∑ a ∈ s, K a z := by
    funext z
    unfold shot
    have hm : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
    conv_lhs => rw [← hm,setIntegral_finset s IntegrableOn.finset]
    simp only [smul_eq_mul]
    rfl
  have h' := memLp_finsetSum s (f:=K) (fun a _ => hi a)
  rw [← he] at h'
  exact (heat_lp μ hd T hp).add h'

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)

theorem field_lp (b : Absorption.Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d)
    (T : ℝ≥0) (hM : Sparse M) (hp : p = 1 ∨ p = 2) :
    MemLp (Function.uncurry (Driven.field b μ d M)) p (Clock.spaceTime T) := by
  let U := Driven.field b μ d M
  have hm : Measurable (Function.uncurry U) :=
    (Driven.field_meas b μ d).comp (f:=fun z => (M,z))
      (measurable_const.prodMk measurable_id)
  refine (forcing_lp b μ hd T hM U hp).of_le hm.aestronglyMeasurable ?_
  have ht : ∀ᵐ z ∂Clock.spaceTime T, z.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  obtain ⟨h₀,he⟩ := finite_solution b μ hd hM hz.1 z.2
  change ‖Driven.field b μ d M z.1 z.2‖ ≤ _
  rw [Real.norm_of_nonneg h₀,he]
  refine (sub_le_self _ (mul_nonneg b.drift ?_)).trans (le_abs_self _)
  exact integral_nonneg (Absorption.smoothed_nonneg (fun _ _ => ((Joint.evolution b).bounds _ _).1) _ _)

theorem generated_valid (b : Absorption.Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d) :
    ∀ᵐ ω ∂P, Valid (slices (generated D L b μ d) ω) := by
  filter_upwards [(boxes D L).1,sparse_history D L] with ω hb hs
  let g := slices (generated D L b μ d) ω
  have hm : Measurable (fun z : Plane => g z.1.toNNReal z.2) :=
    (SHEClosed.Weighted.field_measurable F (generated_pred D L b μ d)).comp
      (f:=fun z : Plane => (ω,z)) (measurable_const.prodMk measurable_id)
  have hl (T : ℝ≥0) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
      MemLp (value g) p (Clock.spaceTime T) := by
    let M := history k (Driven.observed D L ω) T
    refine (memLp_congr_ae (μ:=Clock.spaceTime T) (p:=p) (f:=value g) (g:=Function.uncurry (Driven.field b μ d M))
      ?_).mpr (field_lp b μ hd T (hs T) hp)
    have ht : ∀ᵐ z ∂Clock.spaceTime T, z.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with z hz
    change (generated D L b μ d z.1.toNNReal ω z.2 : ℝ) = Driven.field b μ d M z.1 z.2
    dsimp only [M]
    rw [generated_at D L b μ hd (ω:=ω) (T:=T) (s:=z.1.toNNReal) hb (hs T) (Real.toNNReal_pos.mpr hz.1)
      (Real.toNNReal_le_iff_le_coe.mpr hz.2),Real.coe_toNNReal _ hz.1.le]
  exact ⟨hm,fun n => hl n (Or.inl rfl),fun n => hl n (Or.inr rfl)⟩

theorem stage_rep {a γ : ℝ} (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k)
    (hg : γ ∈ Icc (0:ℝ) 1) :
    represents P read (path (stage D L μ b hk hg)) (stage D L μ b hk hg) :=
  path_rep (generated_valid D L (recipe L b hk hg) μ (by positivity))

end SHEClosed.Actual.PathSpace
