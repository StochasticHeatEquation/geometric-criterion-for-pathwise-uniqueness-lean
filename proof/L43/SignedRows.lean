import L44.R4Entry
import L10A2.Almost

/-! Fubini for the actual signed columns before order is known. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Conv Unified.Couple.Lip
open Unified.Theory10 SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open Unified.Theory11.BandClosure (freeK)
open scoped Unified.Conv
set_option maxHeartbeats 1000000
variable {K : RowK} {d θ θ' : ℝ} {T S : ℝ≥0} {j w g ψ χ : Test}
    {μ : Measure Point} {f : Point → ℝ}

def adj (K : RowK) (T : ℝ≥0) (d : ℝ) (ψ : Test) (x : ST) :=
  ∫ z, spread K d x z * ψ z ∂box T univ

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {u e : α → ℝ}
    {y : α → ST}

theorem bt_int (hu : Integrable u ν) (he : BTest e) :
    Integrable (fun z => u z * e z) ν := by
  obtain ⟨B,hB⟩ := he.2
  exact hu.mul_bdd he.1.aestronglyMeasurable (ae_of_all _ hB)

theorem bt_comp (hy : Measurable y) (hψ : BTest ψ) :
    BTest (fun z => ψ (y z)) := by
  obtain ⟨B,hB⟩ := hψ.2
  exact ⟨hψ.1.comp hy,B,fun _ => hB _⟩

theorem dual_column [SFinite ν] (hk : Rows (box T univ) θ (spread K d))
    (hy : Measurable y) (hu : Integrable u ν) (hψ : BTest ψ) :
    (∫ z, act ν (fun x => spread K d (y x)) u z * ψ z ∂box T univ) =
      ∫ x, u x * adj K T d ψ (y x) ∂ν := by
  obtain ⟨B,hB⟩ := hψ.2
  have hi := ((hk.pull hy).prod hu).mul_bdd (c := B)
    (hψ.1.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hB z.2)
  unfold act
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap (f := fun x z => u x * spread K d (y x) z * ψ z) hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [adj,mul_assoc,integral_const_mul]

theorem origin_int [IsFiniteMeasure μ] (η : FiniteMeasure ℝ)
    (hk : Rows (box T univ) θ (spread K d))
    (hf : Integrable f μ) (hg : Integrable g (box T univ)) :
    Integrable (birthTotal η T μ f g K d) (box T univ) := by
  have hη : Measurable (fun x : ℝ => ((0:ℝ≥0),x)) := measurable_const.prodMk measurable_id
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have ho : Integrable (fun _ : ℝ => (1:ℝ)) η.toMeasure := integrable_const _
  exact ((((hk.pull hη).prod ho).integral_prod_right.add
    (hk.prod hg).integral_prod_right).add ((hk.pull hm).prod hf).integral_prod_right)

theorem dual_origin [IsFiniteMeasure μ] (η : FiniteMeasure ℝ)
    (hk : Rows (box T univ) θ (spread K d))
    (hf : Integrable f μ) (hg : Integrable g (box T univ)) (hψ : BTest ψ) :
    (∫ z, birthTotal η T μ f g K d z * ψ z ∂box T univ) =
      testTotal η T μ f g (adj K T d ψ) := by
  have hη : Measurable (fun x : ℝ => ((0:ℝ≥0),x)) := measurable_const.prodMk measurable_id
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have ho : Integrable (fun _ : ℝ => (1:ℝ)) η.toMeasure := integrable_const _
  have h1 := bt_int ((hk.pull hη).prod ho).integral_prod_right hψ
  have h2 := bt_int (hk.prod hg).integral_prod_right hψ
  have h3 := bt_int ((hk.pull hm).prod hf).integral_prod_right hψ
  unfold birthTotal birth testTotal
  simp only [add_mul]
  erw [integral_add (h1.add h2) h3,integral_add h1 h2,dual_column hk hη ho hψ,
    dual_column hk measurable_id hg hψ,dual_column hk hm hf hψ]
  simp

end Unified.Theory11.Signed43
