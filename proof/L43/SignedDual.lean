import L43.SignedTrace

/-! A change of testing function for arbitrary signed inputs. -/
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

theorem integral_linear {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → ℝ} {y : α → ST} (hy : Measurable y) (hu : Integrable u ν)
    (hψ : BTest ψ) (hχ : BTest χ) (d : ℝ) :
    (∫ x, u x * (ψ (y x) + d * χ (y x)) ∂ν) =
      (∫ x, u x * ψ (y x) ∂ν) + d * ∫ x, u x * χ (y x) ∂ν := by
  have h1 := bt_int hu (bt_comp hy hψ)
  have h2 := bt_int hu (bt_comp hy hχ)
  rw [← integral_const_mul,← integral_add h1 (h2.const_mul d)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem total_linear [IsFiniteMeasure μ] (η : FiniteMeasure ℝ)
    (hf : Integrable f μ) (hg : Integrable g (box T univ))
    (hψ : BTest ψ) (hχ : BTest χ) (d : ℝ) :
    testTotal η T μ f g (fun x => ψ x + d * χ x) =
      testTotal η T μ f g ψ + d * testTotal η T μ f g χ := by
  have hη : Measurable (fun x : ℝ => ((0:ℝ≥0),x)) := measurable_const.prodMk measurable_id
  have hm : Measurable stamp := measurable_fst.prodMk measurable_snd.fst
  have ho : Integrable (fun _ : ℝ => (1:ℝ)) η.toMeasure := integrable_const _
  have ha := integral_linear hη ho hψ hχ d
  simp only [one_mul] at ha
  unfold testTotal
  rw [ha,integral_linear (y := fun x => x) measurable_id hg hψ hχ d,integral_linear hm hf hψ hχ d]
  ring

theorem pair_sub (hw : Integrable w (box T univ)) (hj : Integrable j (box T univ))
    (hψ : BTest ψ) (d : ℝ) :
    (∫ x, (d * w x - j x) * ψ x ∂box T univ) =
      d * (∫ x, w x * ψ x ∂box T univ) - ∫ x, j x * ψ x ∂box T univ := by
  rw [← integral_const_mul,← integral_sub ((bt_int hw hψ).const_mul d) (bt_int hj hψ)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem weak_raw [IsFiniteMeasure μ] (η : FiniteMeasure ℝ)
    (hk : Rows (box T univ) θ (spread K 0)) (hf : Integrable f μ)
    (hg : Integrable g (box T univ)) (hj : Integrable j (box T univ))
    (he : ∀ᵐ z ∂box T univ, w z = birthTotal η T μ f g K 0 z -
      act (box T univ) (spread K 0) j z) (hψ : BTest ψ) :
    (∫ x, w x * ψ x ∂box T univ) =
      testTotal η T μ f g (adj K T 0 ψ) - ∫ x, j x * adj K T 0 ψ x ∂box T univ := by
  have hj' : Integrable (act (box T univ) (spread K 0) j) (box T univ) :=
    (hk.prod hj).integral_prod_right
  rw [← dual_origin η hk hf hg hψ,← dual_column hk (y := fun x => x) measurable_id hj hψ,
    ← integral_sub (bt_int (origin_int η hk hf hg) hψ) (bt_int hj' hψ)]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz,sub_mul]

theorem signed_shift [IsFiniteMeasure μ] (η : FiniteMeasure ℝ)
    (hk : Rows (box T univ) θ (spread K 0)) (hf : Integrable f μ)
    (hg : Integrable g (box T univ)) (hj : Integrable j (box T univ))
    (hw : Integrable w (box T univ))
    (he : ∀ᵐ z ∂box T univ, w z = birthTotal η T μ f g K 0 z -
      act (box T univ) (spread K 0) j z)
    (hψ : BTest ψ) (ha : BTest (adj K T 0 ψ))
    (hc : χ = fun x => ψ x + d * adj K T 0 ψ x) :
    testTotal η T μ f g χ - (∫ x, j x * χ x ∂box T univ) =
      testTotal η T μ f g ψ + ∫ x, (d * w x - j x) * ψ x ∂box T univ := by
  rw [hc,total_linear η hf hg hψ ha d,integral_linear (y := fun x => x) measurable_id hj hψ ha d,
    pair_sub hw hj hψ d,weak_raw η hk hf hg hj he hψ]
  ring

end Unified.Theory11.Signed43
