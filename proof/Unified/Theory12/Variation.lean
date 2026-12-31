import Unified.Theory12.Evolution
import Unified.Theory12.WalshRead

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open scoped Matrix

variable {n : ℕ} {T : ℝ}

def before (t u b : ℝ) := if u ∈ Set.Ico 0 t then b else 0

theorem flux_gate (i j : sites n) (_hT : 0 ≤ T) (u b : ℝ) :
    (1 : Matrix (sites n) (sites n) ℝ) i j * before T u b +
      (∫ s in Set.Ioc 0 T, flux n (T-s) i j * before s u b) =
        semigroup n (T-u) i j * before T u b := by
  by_cases hu : u ∈ Set.Ico 0 T
  · have eq : (fun s => flux n (T-s) i j * before s u b) =
        (Set.Ioi u).indicator (fun s => flux n (T-s) i j * b) := by
      ext s
      simp [before, Set.indicator, hu.1]
    have hs : Set.Ioc 0 T ∩ Set.Ioi u = Set.Ioc u T := by
      ext s
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨lt_of_le_of_lt hu.1 h.1,h.2⟩,h.1⟩⟩
    rw [eq, setIntegral_indicator measurableSet_Ioi, hs, integral_mul_const,
      ← intervalIntegral.integral_of_le hu.2.le, flux_primitive, before, ite_eq_left hu]
    ring
  · have hz : ∫ s in Set.Ioc 0 T, flux n (T-s) i j * before s u b = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have h : u ∉ Set.Ico 0 s := fun h => hu ⟨h.1,h.2.trans_le hs.2⟩
      simp [before,h]
    rw [hz,before,ite_eq_right hu]
    simp

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

theorem primitive_read (i j : sites n) (hT : 0 ≤ T)
    {M : ℝ → Ω → ℝ} {B : ℝ × Ω × ℝ → ℝ}
    (hm : Measurable (Function.uncurry M)) (hb : Measurable B)
    (h : ∀ s, Reads W (M s) (fun z => before s z.1 (B z))) :
    Reads W (fun ω => (1 : Matrix (sites n) (sites n) ℝ) i j * M T ω +
      ∫ s in (0:ℝ)..T, flux n (T-s) i j * M s ω)
      (fun z => semigroup n (T-z.1) i j * before T z.1 (B z)) := by
  have hc : Continuous (fun s => flux n (T-s) i j) :=
    (flux_cont i j).comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  have he := reads_integral (ν := volume.restrict (Set.Ioc 0 T))
    (fun s => reads_scale (flux n (T-s) i j) (h s))
    ((hc.measurable.comp measurable_fst).mul hm) (by
      apply (hc.measurable.comp measurable_fst).mul
      unfold before
      apply Measurable.ite _ (hb.comp measurable_snd) measurable_const
      exact (measurableSet_le measurable_const measurable_snd.fst).inter
        (measurableSet_lt measurable_snd.fst measurable_fst))
    ((reads_L2 (h T)).const_mul C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      apply ae_of_all
      intro z
      by_cases hz : z.1 ∈ Set.Ico 0 s
      · have hz' : z.1 ∈ Set.Ico 0 T := ⟨hz.1,hz.2.trans_le hs.2⟩
        simp only [before,ite_eq_left hz,ite_eq_left hz',norm_mul]
        exact mul_le_mul_of_nonneg_right ((hC s ⟨hs.1.le,hs.2⟩).trans (le_abs_self _))
          (norm_nonneg _)
      · simp [before,hz])
  refine reads_congr (reads_add (reads_scale ((1 : Matrix (sites n) (sites n) ℝ) i j) (h T)) he)
    (ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => (flux_gate i j hT _ _).symm)
  simp only [intervalIntegral.integral_of_le hT]

theorem grid_variation (x : sites n → ℝ) (hT : 0 ≤ T)
    {X M : ℝ → Ω → sites n → ℝ} {B : sites n → ℝ × Ω × ℝ → ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X t ω i))
    (he : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ∀ i,
      X t ω i = driftPath x (fun s => X s ω) t i + M t ω i)
    (hm : ∀ i, Measurable (fun z : ℝ × Ω => M z.1 z.2 i))
    (hb : ∀ i, Measurable (B i))
    (h : ∀ i s, Reads W (fun ω => M s ω i) (fun z => before s z.1 (B i z)))
    (i : sites n) :
    Reads W (fun ω => X T ω i - (semigroup n T *ᵥ x) i)
      (fun z => ∑ j, semigroup n (T-z.1) i j * before T z.1 (B j z)) := by
  refine reads_congr (reads_sum Finset.univ _ _ (fun j => primitive_read i j hT
    (M := fun s ω => M s ω j) (hm j) (hb j) (h j))) ?_ EventuallyEq.rfl
  filter_upwards [hc,he] with ω hω hω'
  exact sub_eq_of_eq_add' (path_variation x (M := fun s => M s ω) hω hT hω' i)

end Unified.Theory12
