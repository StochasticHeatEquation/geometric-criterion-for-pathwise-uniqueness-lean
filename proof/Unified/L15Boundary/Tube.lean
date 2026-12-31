import Unified.L15Boundary.Balance

/-! The exact deterministic dyadic schedule converts the physical
Brownian formula to the centered elapsed-time law, preserving both ends. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Separate
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ} {J : ℕ}
    {p : Trial P F q H a K A h} {δ : Ω → State}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}

def CanonicalTube (p : Trial P F q H a K A h) (J : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 J, ∀ t ∈ stage J i ((2-p.t : ℝ≥0):ℝ),
    p.J (t+p.t) = {z | |z-p.x| < radius K q i}

theorem mesh_range (p : Trial P F q H a K A h) (mesh : h = s J) (small : h ≤ 1/8) :
    1 ≤ J ∧ ((2-p.t : ℝ≥0):ℝ) ≤ 1 - s J := by
  constructor
  · by_contra! bad
    have e : J = 0 := by omega
    rw [mesh,e] at small
    norm_num [s] at small
  · rw [NNReal.coe_sub p.time,← mesh]
    simpa using (p.before_end small).le

set_option maxHeartbeats 1200000 in
theorem survival_eq (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (Q : Measure Ξ) (W : ℝ≥0 → Ξ → ℝ) (y : ℝ) :
    FarPair.survival Q W p.J p.t 2 y =
      survival W Q J ((2-p.t : ℝ≥0):ℝ) K q (y-p.x) := by
  obtain ⟨hj,hu⟩ := mesh_range p mesh small
  unfold FarPair.survival survival
  congr 1
  ext ω
  change (∀ u ∈ Icc p.t (2:ℝ≥0), y + W (u-p.t) ω ∈ p.J u) ↔
    ω ∉ failure (fun _ => y-p.x) W J ((2-p.t : ℝ≥0):ℝ) K q
  rw [stay_iff]
  constructor
  · intro win i hi t ht
    have le : t ≤ 2-p.t := NNReal.coe_le_coe.mp ht.2.1
    have at0 := win (t+p.t) ⟨le_add_self,(le_tsub_iff_right p.time).mp le⟩
    rw [tube i hi t ht,add_tsub_cancel_right] at at0
    change |y + W t ω - p.x| < radius K q i at at0
    rw [show y+W t ω-p.x = y-p.x+W t ω by ring] at at0
    exact at0
  · intro win u hu'
    let t := u-p.t
    have ht : t ∈ ⋃ i ∈ Finset.Icc 1 J, stage J i ((2-p.t : ℝ≥0):ℝ) := by
      rw [stage_cover hj hu]
      exact NNReal.coe_le_coe.mpr (tsub_le_tsub_right hu'.2 p.t)
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp ht
    have at0 := tube i hi t mem
    have id : t+p.t = u := tsub_add_cancel_of_le hu'.1
    rw [id] at at0
    rw [at0]
    change |y+W t ω-p.x| < radius K q i
    rw [show y+W t ω-p.x = y-p.x+W t ω by ring]
    exact win i hi t mem

theorem charge_eq (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (sch : FarPair.Schedule Ξ Q W p.t p.x p.J) (ν : Measure ℝ) :
    (∫ y, FarPair.survival Q W p.J p.t 2 y ∂ν) =
      ∫ z, survival W Q J ((2-p.t : ℝ≥0):ℝ) K q z ∂centered p.x ν := by
  let g := survival W Q J ((2-p.t : ℝ≥0):ℝ) K q
  have mb : Measurable (FarPair.survival Q W p.J p.t 2) :=
    sch.borel 2 ⟨p.time,le_rfl⟩ p.t ⟨le_rfl,p.time⟩
  have mg : Measurable g := by
    have eq : g = fun z => FarPair.survival Q W p.J p.t 2 (z+p.x) := by
      funext z
      rw [survival_eq tube mesh small,add_sub_cancel_right] <;> rfl
    rw [eq]
    exact mb.comp (measurable_id.add measurable_const)
  have shift : Measurable (fun z : ℝ => z-p.x) := measurable_id.sub measurable_const
  rw [centered,integral_map shift.aemeasurable mg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (survival_eq tube mesh small Q W))

theorem initialMean_iff_balance (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (sch : FarPair.Schedule Ξ Q W p.t p.x p.J)
    (value : ∀ᵐ w ∂P.restrict p.cut,
      p.X 2 p.t w = ∫ y, FarPair.survival Q W p.J p.t 2 y ∂(δ w).toMeasure) :
    DS5.Cut.InitialMean p δ W Q J ↔ Balance p := by
  have eq : p.X 2 p.t =ᵐ[P.restrict p.cut] fun w =>
      ∫ z, survival W Q J ((2-p.t : ℝ≥0):ℝ) K q z ∂centered p.x (δ w).toMeasure :=
    value.mono fun w hw => hw.trans (charge_eq tube mesh small sch _)
  rw [balance_iff]
  exact ⟨fun h => Filter.EventuallyEq.trans h eq.symm,fun h => h.trans eq⟩

end SHEUnified.PairFive.Separate
