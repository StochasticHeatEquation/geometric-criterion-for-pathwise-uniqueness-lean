import Unified.DotTakeover.NG.Steps
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

section Mesh
variable {t : ℝ≥0}

theorem on_mesh (M : Mesh 0 t) {s : ℝ≥0} (hs : s ∈ Ioc 0 t) (k : ℕ) :
    ∃ i ≤ k, s ∈ Ioc (M.p k i) (M.p k (i+1)) := by
  have hex : ∃ i, s ≤ M.p k (i+1) := ⟨k,(M.last k).symm ▸ hs.2⟩
  refine ⟨Nat.find hex,Nat.find_min' hex (m := k) (by rw [M.last]; exact hs.2),
    ?_,Nat.find_spec hex⟩
  by_cases h : Nat.find hex = 0
  · rw [h,M.start]; exact hs.1
  · have hh := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    exact lt_of_not_ge hh

theorem mesh_value (M : Mesh 0 t) {s : ℝ≥0} {k i : ℕ} (hi : i ≤ k)
    (hs : s ∈ Ioc (M.p k i) (M.p k (i+1))) (g : ℝ≥0 → ℝ) :
    (M.total (fun l r => if s ∈ Ioc l r then g l else 0) k) = g (M.p k i) := by
  unfold Mesh.total
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · exact ite_eq_left hs
  intro j _ h
  apply ite_eq_right
  rintro ⟨h₁,h₂⟩
  rcases lt_or_gt_of_ne h with hj|hj
  · exact hs.1.not_ge (h₂.trans (M.mono k hj))
  · exact h₁.not_ge (hs.2.trans (M.mono k hj))

end Mesh

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} {ν : Measure B} {π : B → Ω} {τ : B → ℝ≥0}
    {F : Filtration ℝ≥0 m} {t : ℝ≥0}

structure Matched (P : Measure Ω) (ν : Measure B) (U : ℕ → Ω → ℝ) (V : B → ℝ) : Prop where
  left : ∀ k, Integrable (U k) P
  right : Integrable V ν
  lim : Tendsto (fun k => ∫ ω, U k ω ∂P) atTop (𝓝 (∫ p, V p ∂ν))

theorem Matched.sum {ι : Type*} [Fintype ι] {U : ι → ℕ → Ω → ℝ} {V : ι → B → ℝ}
    (h : ∀ i, Matched P ν (U i) (V i)) :
    Matched P ν (fun k ω => ∑ i, U i k ω) (fun p => ∑ i, V i p) := by
  refine ⟨fun k => integrable_finsetSum _ fun i _ => (h i).left k,
    integrable_finsetSum _ fun i _ => (h i).right,?_⟩
  simp_rw [integral_finsetSum _ (fun i _ => (h i).right)]
  have he (k) : (∫ ω, ∑ i, U i k ω ∂P) = ∑ i, ∫ ω, U i k ω ∂P :=
    integral_finsetSum _ (fun i _ => (h i).left k)
  simp_rw [he]
  exact tendsto_finsetSum _ (fun i _ => (h i).lim)

theorem Matched.congr {U U' : ℕ → Ω → ℝ} {V V' : B → ℝ}
    (h : Matched P ν U V) (hu : ∀ k ω, U k ω = U' k ω) (hv : ∀ p, V p = V' p) :
    Matched P ν U' V' := by
  rwa [← funext (fun k => funext (hu k)),← funext hv]

theorem match_cells (M : Mesh 0 t)
    (hp : QuasiMeasurePreserving π ν P) (ht : Measurable τ) (hs : ∀ᵐ p ∂ν, τ p ∈ Ioc 0 t)
    {H : ℝ≥0 → Ω → ℝ} {V Z : B → ℝ} {D : ℝ} {Δ : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hi : Integrable Z ν) (hm : Adapted F H)
    (hb : ∀ᵐ ω ∂P, Continuous (fun s => H s ω) ∧ ∀ s, |H s ω| ≤ D)
    (he : ∀ᵐ p ∂ν, H (τ p) (π p) = V p)
    (hcell : ∀ l r, l ≤ r → Mean P (fun ω => H l ω * Δ l r ω)
      (∫ p, cell π τ (H l) Z l r p ∂ν)) :
    Matched P ν (fun k ω => M.total (fun l r => H l ω * Δ l r ω) k)
      (fun p => V p * Z p) := by
  let Y := fun k p => M.total (fun l r => cell π τ (H l) Z l r p) k
  have hc (k i) := hcell _ _ (M.mono k (Nat.le_succ i))
  have hi' (k i) := cell_integrable hp ht hi ((hm (M.p k i)).mono (F.le _) le_rfl)
    (hb.mono fun _ h => h.2 (M.p k i)) (M.p k i) (M.p k (i+1))
  have hy (k) : Integrable (Y k) ν := integrable_finsetSum _ fun i _ => hi' k i
  have hx (k) : Mean P (fun ω => M.total (fun l r => H l ω * Δ l r ω) k)
      (∫ p, Y k p ∂ν) := by
    unfold Y Mesh.total
    rw [integral_finsetSum _ fun i _ => hi' k i]
    exact Mean.sum fun i _ => hc k i
  have val (k i p) (hi : i ≤ k) (hs : τ p ∈ Ioc (M.p k i) (M.p k (i+1))) :
      Y k p = H (M.p k i) (π p) * Z p := by
    have hcell (l r) : cell π τ (H l) Z l r p =
        if τ p ∈ Ioc l r then H l (π p) * Z p else 0 := by
      by_cases h : τ p ∈ Ioc l r <;> simp [cell,indicator,h]
    unfold Y
    simp_rw [hcell]
    exact mesh_value M hi hs (fun l => H l (π p) * Z p)
  have b (k) : ∀ᵐ p ∂ν, ‖Y k p‖ ≤ D * ‖Z p‖ := by
    filter_upwards [hs,hp.ae hb] with p h h'
    obtain ⟨i,hi,hs'⟩ := on_mesh M h k
    rw [val k i p hi hs',norm_mul]
    exact mul_le_mul_of_nonneg_right (h'.2 _) (norm_nonneg _)
  have lim : ∀ᵐ p ∂ν, Tendsto (fun k => Y k p) atTop (𝓝 (V p * Z p)) := by
    filter_upwards [hs,hp.ae hb,he] with p h h' hv
    let g := fun l => H l (π p) * Z p
    rw [← hv]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [M.osc (h'.1.mul (continuous_const (y := Z p))) hε] with k hk
    obtain ⟨i,hi,hs'⟩ := on_mesh M h k
    rw [val k i p hi hs',dist_comm,Real.dist_eq]
    exact hk i hi _ ⟨hs'.1.le,hs'.2⟩
  have hd := hi.norm.const_mul D
  refine ⟨fun k => (hx k).1,hd.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hy k).1) lim) ?_,?_⟩
  · filter_upwards [hp.ae hb,he] with p h hv
    rw [← hv,norm_mul]
    exact mul_le_mul_of_nonneg_right (h.2 _) (norm_nonneg _)
  · exact (tendsto_integral_of_dominated_convergence _ (fun k => (hy k).1) hd b lim).congr
      (fun k => (hx k).2.symm)

end Unified.NG
