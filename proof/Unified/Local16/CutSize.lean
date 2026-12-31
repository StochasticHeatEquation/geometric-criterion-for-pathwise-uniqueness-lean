import Unified.Local16.CutChange

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

variable {η γ δ K N : ℝ} {n : ℕ}

def testBudget (n : ℕ) (C e q δ N : ℝ) :=
  (n:ℝ) * (C * (δ + δ ^ e + N^(1-q) * δ^(-q/2)))

theorem choose_sizes (a : Index) (hγ : 1 / a.val ≤ γ ∧ γ < 1) (K C : ℝ) (n : ℕ)
    (hη : 0 < η) (hq : 1 < q) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧ ∃ N l : ℝ, 0 < N ∧
      AdmissibleCut a δ N γ K l ∧ testBudget n C ((1-a.val*γ/2)/a.val) q δ N ≤ η/4 := by
  let e := (1-a.val*γ/2)/a.val
  have ha := zero_lt_one.trans a.property.1
  have he : 0 < e := div_pos (sub_pos.mpr ((div_lt_one (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_lt_of_lt_one_right ha hγ.2).trans a.property.2))) ha
  let F := fun δ : ℝ => (n:ℝ) * (C * (δ + δ^e))
  have hf : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hf' : Continuous F := continuous_const.mul
      (continuous_const.mul (continuous_id'.add (Real.continuous_rpow_const he.le)))
    simpa only [F,Real.zero_rpow he.ne',add_zero,mul_zero] using
      (hf'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hv : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 ∧ F δ < η/4 :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
      (hf.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨δ₀,h₀,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  refine ⟨δ₀,h₀,fun δ hδ => ⟨(hsub hδ).1,?_⟩⟩
  have ht : Tendsto (fun N : ℝ => N^(1-q)) atTop (𝓝 0) := by
    rw [show 1-q = -(q-1) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have hb : Tendsto (testBudget n C e q δ) atTop (𝓝 (F δ)) := by
    unfold testBudget
    simpa only [F,zero_mul,add_zero] using
      (((ht.mul_const (δ^(-q/2))).const_add (δ+δ^e)).const_mul C).const_mul (n:ℝ)
  obtain ⟨N,hN,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hb.eventually (gt_mem_nhds (hsub hδ).2))).exists
  obtain ⟨l,hl⟩ := (eventually_half a hδ.1 hN.le hγ.2 K).exists
  exact ⟨N,l,hN,hl,le_of_lt hb'⟩

end Unified.Local16.Control
