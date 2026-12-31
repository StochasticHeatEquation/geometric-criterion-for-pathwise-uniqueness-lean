import Unified.Theory11.SpectralCover
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Deterministic outer windows in strict-zoom-radius-proof. The two translated
copies have separate indices, including at their common centre zero. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Unified.Theory11.SpectralCover

abbrev OuterIndex (b : ℝ) (n : ℕ) := Bool × Fin (number b n)

def outerCenter (b : ℝ) (n : ℕ) (j : OuterIndex b n) :=
  center b n j.2 + if j.1 then 1 else -1

def outerWindow (b : ℝ) (n : ℕ) (j : OuterIndex b n) :=
  Ioo (outerCenter b n j - width b n) (outerCenter b n j + width b n)

variable {b : ℝ}

theorem outer_center_bound (hb : 0 < b) (n : ℕ) (j : OuterIndex b n) :
    |outerCenter b n j| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := center_mem hb n j.2
  rw [abs_le,outerCenter]
  split <;> constructor <;> linarith

theorem outer_cover (hb : 0 < b) (n : ℕ) :
    Icc (-2:ℝ) 2 ⊆ ⋃ j, outerWindow b n j := by
  rintro x ⟨hl,hr⟩
  rcases le_total x 0 with hx|hx
  · have hm : x+1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interval_cover hb n hm)
    obtain ⟨ha,hb'⟩ := hi
    refine mem_iUnion.mpr ⟨(false,i),?_⟩
    simp only [outerWindow,outerCenter,Bool.false_eq_true,ite_false,mem_Ioo]
    constructor <;> linarith
  · have hm : x-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interval_cover hb n hm)
    obtain ⟨ha,hb'⟩ := hi
    refine mem_iUnion.mpr ⟨(true,i),?_⟩
    simp only [outerWindow,outerCenter,ite_true,mem_Ioo]
    constructor <;> linarith

theorem outer_card (b : ℝ) (n : ℕ) :
    Fintype.card (OuterIndex b n) = 2 * number b n := by
  change Fintype.card (Bool × Fin (number b n)) = _
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

lemma outer_card_zero (b : ℝ) : Fintype.card (OuterIndex b 0) = 6 := by
  simp [number,pieces,width]

lemma outer_endpoints (hb : 0 < b) (n : ℕ) :
    (∃ j, (-2:ℝ) ∈ outerWindow b n j) ∧ (∃ j, (0:ℝ) ∈ outerWindow b n j) ∧
      (∃ j, (2:ℝ) ∈ outerWindow b n j) := by
  refine ⟨mem_iUnion.mp (outer_cover hb n ?_), mem_iUnion.mp (outer_cover hb n ?_),
    mem_iUnion.mp (outer_cover hb n ?_)⟩ <;> norm_num

theorem outer_num (hb : b ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (Fintype.card (OuterIndex b n) : ℝ) ≤ 8 * (Real.sqrt b)⁻¹ ^ n := by
  rw [outer_card,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_eq_rpow]
  linarith [num hb n]

theorem outer_size (hb : b ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (Fintype.card (OuterIndex b n) : ℝ) ≤ 8 * b ^ (-(n:ℝ) / 2) := by
  rw [neg_div,Real.rpow_neg hb.1.le,show (n : ℝ)/2 = (1/2:ℝ)*n by ring,
    Real.rpow_mul_natCast hb.1.le,← Real.sqrt_eq_rpow,← inv_pow]
  exact outer_num hb n

theorem outer_mesh_eq (b : ℝ) (n : ℕ) :
    (⨆ j, Metric.ediam (outerWindow b n j)) = ENNReal.ofReal (2 * Real.sqrt (b ^ n)) := by
  have he (j : OuterIndex b n) :
      Metric.ediam (outerWindow b n j) = ENNReal.ofReal (2 * Real.sqrt (b ^ n)) := by
    rw [outerWindow,Real.ediam_Ioo,width]
    congr 1
    ring
  refine le_antisymm (iSup_le fun j => (he j).le) ?_
  let j : OuterIndex b n := (false,⟨0,Nat.succ_pos _⟩)
  exact (he j).symm.le.trans (le_iSup (fun i => Metric.ediam (outerWindow b n i)) j)

theorem outer_mesh (hb : b ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => ⨆ j, Metric.ediam (outerWindow b n j)) atTop (𝓝 0) := by
  simp only [outer_mesh_eq]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2
  simpa [Function.comp_def] using ((ENNReal.continuous_ofReal.tendsto _).comp
    (ht.sqrt.const_mul 2))

theorem outer_two_cover (hb : b ∈ Ioo (0:ℝ) 1) :
    (∀ n j, |outerCenter b n j| ≤ 2) ∧
    (∀ n j, outerWindow b n j =
      Ioo (outerCenter b n j - Real.sqrt (b ^ n)) (outerCenter b n j + Real.sqrt (b ^ n))) ∧
    (∀ n, Icc (-2:ℝ) 2 ⊆ ⋃ j, outerWindow b n j) ∧
    (∀ n, (Fintype.card (OuterIndex b n) : ℝ) ≤ 8 * (Real.sqrt b)⁻¹ ^ n) ∧
    Tendsto (fun n => ⨆ j, Metric.ediam (outerWindow b n j)) atTop (𝓝 0) :=
  ⟨outer_center_bound hb.1,fun _ _ => rfl,outer_cover hb.1,outer_num hb,outer_mesh hb⟩

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.OuterIndex
#print axioms Unified.Theory11.SpectralCover.OuterIndex
#check Unified.Theory11.SpectralCover.outerCenter
#print axioms Unified.Theory11.SpectralCover.outerCenter
#check Unified.Theory11.SpectralCover.outerWindow
#print axioms Unified.Theory11.SpectralCover.outerWindow
#check Unified.Theory11.SpectralCover.outer_center_bound
#print axioms Unified.Theory11.SpectralCover.outer_center_bound
#check Unified.Theory11.SpectralCover.outer_cover
#print axioms Unified.Theory11.SpectralCover.outer_cover
#check Unified.Theory11.SpectralCover.outer_card
#print axioms Unified.Theory11.SpectralCover.outer_card
#check Unified.Theory11.SpectralCover.outer_card_zero
#print axioms Unified.Theory11.SpectralCover.outer_card_zero
#check Unified.Theory11.SpectralCover.outer_endpoints
#print axioms Unified.Theory11.SpectralCover.outer_endpoints
#check Unified.Theory11.SpectralCover.outer_num
#print axioms Unified.Theory11.SpectralCover.outer_num
#check Unified.Theory11.SpectralCover.outer_size
#print axioms Unified.Theory11.SpectralCover.outer_size
#check Unified.Theory11.SpectralCover.outer_mesh_eq
#print axioms Unified.Theory11.SpectralCover.outer_mesh_eq
#check Unified.Theory11.SpectralCover.outer_mesh
#print axioms Unified.Theory11.SpectralCover.outer_mesh
#check Unified.Theory11.SpectralCover.outer_two_cover
#print axioms Unified.Theory11.SpectralCover.outer_two_cover
