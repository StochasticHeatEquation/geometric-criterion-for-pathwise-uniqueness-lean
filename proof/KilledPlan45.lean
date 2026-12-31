import KilledBound45

/-! The concrete moving windows used on p. 56 give an original L44
Plan. There is no graphical support premise at positive times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Theory07 Unified.Theory07.Killing
variable {n i : ℕ} {K q : ℝ}

def stage45 (n : ℕ) (K q : ℝ) (i : ℕ) : Stage where
  cut := (Killing.v n i).toNNReal
  length := (Killing.v n (i-1)).toNNReal - (Killing.v n i).toNNReal
  domain := (-radius K q i,radius K q i)

theorem stage_end45 (hi : i ∈ Finset.Icc 1 n) (K q : ℝ) :
    0 < (stage45 n K q i).length ∧
      (stage45 n K q i).last = (Killing.v n (i-1)).toNNReal := by
  have he : (Killing.v n i).toNNReal < (Killing.v n (i-1)).toNNReal := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (v_nonneg (Finset.mem_Icc.mp hi).2),
      Real.coe_toNNReal _ (switch_pos hi).le]
    exact switch_lt (Finset.mem_Icc.mp hi).1 n
  exact ⟨tsub_pos_of_lt he,add_tsub_cancel_of_le he.le⟩

theorem stage_fits45 (hi : i ∈ Finset.Icc 1 n) (hK : 0 < K) (hq : 2 < q) :
    Fits (dyadic45 n K q) (stage45 n K q i) := by
  let z := stage45 n K q i
  have hcut : (z.cut:ℝ) = Killing.v n i :=
    Real.coe_toNNReal _ (v_nonneg (Finset.mem_Icc.mp hi).2)
  have hend : (z.last:ℝ) = Killing.v n (i-1) := by
    rw [show z.last = _ from (stage_end45 hi K q).2,Real.coe_toNNReal _ (switch_pos hi).le]
  constructor
  · intro x hx
    have h1 : Killing.v n i ≤ (z.cut:ℝ) := hcut.ge
    have h2 : (z.cut:ℝ) ≤ Killing.v n (i-1) :=
      hcut.le.trans (switch_lt (Finset.mem_Icc.mp hi).1 n).le
    exact abs_lt.mp (hx i hi h1 h2)
  intro t ht x
  have lo : Killing.v n i < t := hcut.ge.trans_lt (NNReal.coe_lt_coe.mpr ht.1)
  have up : (t:ℝ) ≤ Killing.v n (i-1) := (NNReal.coe_le_coe.mpr ht.2).trans hend.le
  constructor
  · exact fun h => abs_lt.mp (h i hi lo.le up)
  intro hx j _ _ hu
  have hji : j ≤ i := by
    by_contra! h
    exact lo.not_ge (hu.trans (v_anti n (show i ≤ j-1 by omega)))
  exact (abs_lt.mpr (show -radius K q i < x ∧ x < radius K q i from hx)).trans_le
    (radius_anti hK hq hji)

theorem dyadic_plan45 (n : ℕ) (hK : 0 < K) (hq : 2 < q) :
    ∃ r, Plan (dyadic45 n K q) r (Killing.v n 0).toNNReal ∧
      ∀ z ∈ r, ∃ i ∈ Finset.Icc 1 n, z = stage45 n K q i := by
  suffices h : ∀ a b : ℕ, b+a = n →
      ∃ r, Plan (dyadic45 n K q) r (Killing.v n b).toNNReal ∧
        ∀ z ∈ r, ∃ i ∈ Finset.Icc 1 n, z = stage45 n K q i from h n 0 (zero_add _)
  intro a
  induction a with
  | zero =>
    intro b hb
    have he : (Killing.v n b).toNNReal = 0 := by simp [Killing.v,show b = n by omega]
    rw [he]
    exact ⟨[],.start,by simp⟩
  | succ a ih =>
    intro b hb
    have hi : b+1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
    obtain ⟨r,hp,hr⟩ := ih (b+1) (by omega)
    have h := Plan.next hp (stage_end45 hi K q).1 (stage_fits45 hi hK hq)
    rw [(stage_end45 hi K q).2,Nat.add_sub_cancel] at h
    refine ⟨_,h,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · exact ⟨b+1,hi,e⟩
    exact hr z e

end Unified.DotTakeover.L44
