import SHEUnified.R4.BandEstimate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Theory12
open scoped NNReal ENNReal
namespace SHEUnified.R4

variable {Ω : Type*} {D W H K M N : ℝ≥0 → Ω → ℝ}

/-- On a band excursion all left endpoints in the difference of the two
mesh prefixes fall strictly after a and at most b. No stopping index or
measurability of the excursion interval is needed. -/
theorem mesh_interval {a b : ℝ≥0} {ω : Ω} {k : ℕ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioc a b, D s ω ∈ Icc 0 (width (bandIndex k)))
    (n : ℕ) :
    leftSum (meshWeight D H K k n) (meshChange W n) (meshFloor n b+1) ω -
      leftSum (meshWeight D H K k n) (meshChange W n) (meshFloor n a+1) ω =
    (2:ℝ)^k * ((meshSum H W n b ω - meshSum H W n a ω) -
      (meshSum K W n b ω - meshSum K W n a ω)) := by
  have ht := Nat.succ_le_succ (meshFloor_mono n hab)
  unfold meshSum leftSum
  rw [← Finset.sum_Ico_eq_sub _ ht,← Finset.sum_Ico_eq_sub _ ht,
    ← Finset.sum_Ico_eq_sub _ ht,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hj
  have hw := h _ (mesh_in_interval ha hb)
  simp only [meshWeight,bandWeight,ite_eq_left hw,meshValues]
  ring

theorem mesh_quiet {a b T : ℝ≥0} {ω : Ω} {k n : ℕ} (hab : a ≤ b) (hbt : b ≤ T)
    (h : ∀ s ∈ Ioc a b, D s ω ∈ Icc 0 (width (bandIndex k)))
    (hg : ω ∉ scaleEvent T D H K W k n) :
    (meshSum H W n b ω - meshSum H W n a ω) - (meshSum K W n b ω - meshSum K W n a ω)
      ≤ width (bandIndex k) / 4 := by
  have small (s : ℝ≥0) (hs : s ≤ T) :
      |leftSum (meshWeight D H K k n) (meshChange W n) (meshFloor n s+1) ω| < 1/8 := by
    have hsq : leftSum (meshWeight D H K k n) (meshChange W n) (meshFloor n s+1) ω ^ 2 <
        1/64 := lt_of_not_ge fun hge => hg ⟨_,Nat.succ_le_succ (meshFloor_mono n hs),hge⟩
    rw [abs_lt]
    constructor <;> nlinarith
  rw [band_width,show ((2:ℝ)^k)⁻¹ / 4 = ((1:ℝ)/4) / 2^k by ring]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,← mesh_interval (D := D) hab h n]
  linarith only [(abs_lt.mp (small a (hab.trans hbt))).1,(abs_lt.mp (small b hbt)).2]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {C : ℝ}

/-- For the same scalar Brownian motion, every sufficiently small
dyadic band satisfies the path criterion on the entire countable grid. -/
theorem brownian_quiet (hw : CellBrownian P F W) (hd : Adapted F D)
    (hh : Adapted F H) (hk : Adapted F K)
    (ch : ∀ᵐ ω ∂P, Continuous (fun s => H s ω))
    (ck : ∀ᵐ ω ∂P, Continuous (fun s => K s ω))
    (hm : IsBrownianIntegral P W H M) (hn : IsBrownianIntegral P W K N)
    (hc : 0 ≤ C) (hl : ∀ s ω, |H s ω - K s ω| ≤ C * |D s ω|) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, quietBand T (fun s => D s ω)
      (fun s => M s ω) (fun s => N s ω) (bandIndex k) := by
  obtain ⟨r,_,hobs⟩ := mesh_observations hw ch ck hm hn
  filter_upwards [hobs,mesh_escape hw hd hh hk hc hl T r] with ω ho he
  refine he.mono fun k hg i j hcross => ?_
  have ht := ((ho j).1.sub (ho i).1).sub ((ho j).2.sub (ho i).2)
  exact le_of_tendsto_of_frequently ht
    (hg.mono fun _ good => mesh_quiet hcross.1 hcross.2.1 hcross.2.2 good)

end SHEUnified.R4
