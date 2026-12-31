import Unified.CoupleAugment
import Unified.CouplePRM
import Unified.PoissonUnit
import Unified.ClockTail

/-! Bounded rational rectangles for the marked Poisson input. The mark
lower boundary stays strictly positive in every coordinate. -/
open MeasureTheory MeasurableSpace Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)

abbrev JumpIndex := ℕ × ℚ × ℚ × ℚ

namespace JumpBoxes

abbrev Space := ℝ × ℝ × ℝ
def embed (p : Point) : Space := (p.1,p.2)
lemma meas_embed : Measurable embed := measurable_fst.coe_nnreal_real.prodMk measurable_snd

def box (n : ℕ) : Set Point :=
  Ioc 0 (n:ℝ≥0) ×ˢ Ioc (-(n:ℝ)) n ×ˢ Ioc ((n:ℝ)+1)⁻¹ n

lemma meas_box (n : ℕ) : MeasurableSet (box n) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

lemma finite_box (a : Index) (n : ℕ) : intensity a (box n) ≠ ∞ := by
  have ht : (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ) (Ioc 0 n) < ∞ := by
    refine (Measure.comap_apply_le _ _ measurableSet_Ioc.nullMeasurableSet).trans_lt ?_
    refine lt_of_le_of_lt (measure_mono (t:=Ioc (0:ℝ) n) ?_) (by rw [Real.volume_Ioc]; finiteness)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  have hz : marks a (Ioc ((n:ℝ)+1)⁻¹ n) < ∞ := by
    apply lt_of_le_of_lt (measure_mono Ioc_subset_Ioi_self)
    rw [marks_above a (by positivity)]
    exact ENNReal.ofReal_lt_top
  rw [box,intensity_rectangle,Real.volume_Ioc]
  exact (ENNReal.mul_lt_top ht (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz)).ne

lemma mono_box : Monotone box := by
  intro n k h
  have hh : (n:ℝ) ≤ k := by exact_mod_cast h
  exact prod_mono (Ioc_subset_Ioc le_rfl (by exact_mod_cast h)) (prod_mono
    (Ioc_subset_Ioc (neg_le_neg hh) hh)
    (Ioc_subset_Ioc (inv_anti₀ (by positivity) (by linarith)) hh))

lemma cover : ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, p ∈ ⋃ n, box n := by
  have ht : ∀ᵐ t ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ), 0 < t := by
    rw [ae_iff, show {t : ℝ≥0 | ¬ 0 < t} = {0} by ext; simp]
    apply nonpos_iff_eq_zero.mp
    apply (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
    simp
  have hz : ∀ᵐ p ∂intensity a, 0 < p.1 := Measure.quasiMeasurePreserving_fst.ae ht
  have hN := D.N_null_of_intensity_null
    (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_fst).compl (ae_iff.mp hz)
  filter_upwards [D.positive_marks,hN] with ω hw hn
  filter_upwards [hw,show ∀ᵐ p ∂D.N ω, 0 < p.1 from ae_iff.mpr hn] with p hmark htime
  obtain ⟨n,hn⟩ := exists_nat_gt (max (p.1:ℝ) (max |p.2.1| (max p.2.2 p.2.2⁻¹)))
  simp only [max_lt_iff,abs_lt] at hn
  exact mem_iUnion.mpr ⟨n,⟨htime,by exact_mod_cast hn.1.le⟩,
    ⟨hn.2.1.1,hn.2.1.2.le⟩,(inv_lt_comm₀ (by positivity) hmark).mpr
      (hn.2.2.2.trans (lt_add_one _)),hn.2.2.1.le⟩

def lower (q : ℚ × ℚ × ℚ) : Set Space :=
  Iic (q.1:ℝ) ×ˢ Iic (q.2.1:ℝ) ×ˢ Iic (q.2.2:ℝ)

lemma meas_lower (q : ℚ × ℚ × ℚ) : MeasurableSet (lower q) :=
  measurableSet_Iic.prod (measurableSet_Iic.prod measurableSet_Iic)

def cells := ⋃ q : ℚ, {Iic (q:ℝ)}
lemma span_cells : IsCountablySpanning cells := by
  refine ⟨fun n => Iic ((n:ℚ):ℝ),fun n => mem_iUnion.mpr ⟨n,rfl⟩,eq_univ_of_forall fun x => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact mem_iUnion.mpr ⟨n,by simpa using hn.le⟩

def orthants := image2 (· ×ˢ ·) cells (image2 (· ×ˢ ·) cells cells)
lemma pi_orthants : IsPiSystem orthants :=
  Real.isPiSystem_Iic_rat.prod (Real.isPiSystem_Iic_rat.prod Real.isPiSystem_Iic_rat)
lemma gen_orthants : (inferInstance : MeasurableSpace Space) = generateFrom orthants := by
  have hc : generateFrom cells = (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat).symm
  exact (generateFrom_eq_prod hc (generateFrom_eq_prod hc hc span_cells span_cells)
    span_cells (span_cells.prod span_cells)).symm

def window (a : Index) (n : ℕ) : Window a := ⟨box n,meas_box n,finite_box a n⟩
end JumpBoxes
open JumpBoxes

def jumpCell (a : Index) (i : JumpIndex) : Window a :=
  (window a i.1).take (embed ⁻¹' lower i.2) (meas_embed (meas_lower i.2))

/-- Every observation is a half-open rectangle with rational endpoints.
The first interval is pulled back from real time to nonnegative time. -/
theorem jumpCell_carrier (a : Index) (n : ℕ) (t x z : ℚ) :
    (jumpCell a (n,t,x,z)).carrier =
      (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc 0 (min (n:ℝ) (t:ℝ))) ×ˢ
        Ioc (-(n:ℝ)) (min (n:ℝ) (x:ℝ)) ×ˢ
          Ioc ((n:ℝ)+1)⁻¹ (min (n:ℝ) (z:ℝ)) := by
  ext p
  simp only [jumpCell,Window.take,window,box,lower,embed,mem_inter_iff,mem_prod,
    mem_preimage,mem_Ioc,mem_Iic,le_min_iff]
  have h₁ : (0:ℝ) < p.1 ↔ 0 < p.1 := by exact_mod_cast Iff.rfl
  have h₂ : (p.1:ℝ) ≤ (n:ℝ) ↔ p.1 ≤ (n:ℝ≥0) := by exact_mod_cast Iff.rfl
  rw [h₁,h₂]
  tauto

end Unified.Couple
#print axioms Unified.Couple.JumpBoxes.cover
