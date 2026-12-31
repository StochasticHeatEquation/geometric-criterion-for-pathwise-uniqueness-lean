import Unified.Local19.Rolle
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Double zeros for gauss-hermite-remainder-proof (25b7dffd).
The extra point may be either endpoint. The 19 data nodes are interior. -/

noncomputable section
open Finset Polynomial
open Set (Ioo Icc)

namespace Unified.Local19

theorem hermite_fit {v : Fin 19 → ℝ} (hv : Function.Injective v) (f : ℝ → ℝ) :
    ∃ P : ℝ[X], P.natDegree < 38 ∧ (∀ i, P.eval (v i) = f (v i)) ∧
      ∀ i, P.derivative.eval (v i) = deriv f (v i) := by
  let Q := Lagrange.nodal univ v
  have hi : Set.InjOn v (↑(univ : Finset (Fin 19))) := hv.injOn
  have hq (i) : Q.eval (v i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
  have hd (i) : Q.derivative.eval (v i) ≠ 0 := by
    unfold Q
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)]
    exact Lagrange.eval_nodal_not_at_node fun j hj h => (mem_erase.mp hj).1 (hv h).symm
  have hb (r : Fin 19 → ℝ) : (Lagrange.interpolate univ v r).natDegree < 19 := by
    by_cases h : Lagrange.interpolate univ v r = 0
    · simp [h]
    rw [natDegree_lt_iff_degree_lt h]
    simpa using Lagrange.degree_interpolate_lt r hi
  let P := Lagrange.interpolate univ v (f ∘ v)
  let r := fun i => (deriv f (v i) - P.derivative.eval (v i)) / Q.derivative.eval (v i)
  let R := Lagrange.interpolate univ v r
  refine ⟨P + Q * R, ?_, ?_, ?_⟩
  · have hn : Q.natDegree = 19 := by simp [Q]
    exact (natDegree_add_le _ _).trans_lt (max_lt ((hb _).trans (by decide))
      ((natDegree_mul_le).trans_lt (by rw [hn]; have : R.natDegree < 19 := hb r; omega)))
  · intro i
    rw [eval_add, eval_mul, hq, zero_mul, add_zero]
    exact Lagrange.eval_interpolate_at_node _ hi (mem_univ i)
  · intro i
    have hr : R.eval (v i) = r i := Lagrange.eval_interpolate_at_node _ hi (mem_univ i)
    rw [map_add, derivative_mul, eval_add, eval_add, eval_mul, eval_mul, hq, zero_mul,
      add_zero, hr]
    unfold r
    rw [mul_div_cancel₀ _ (hd i)]
    ring

theorem double_rolle {l h : ℝ} {g : ℝ → ℝ} (hc : ContinuousOn g (Icc l h))
    (hd : ∀ x ∈ Ioo l h, AnalyticAt ℝ g x) (s d : Finset ℝ)
    (hs : s.card = 20) (hdc : d.card = 19) (hdsub : d ⊆ s)
    (hu : ∀ x ∈ s, x ∈ Icc l h) (hu' : ∀ x ∈ d, x ∈ Ioo l h)
    (hz : ∀ x ∈ s, g x = 0) (hz' : ∀ x ∈ d, deriv g x = 0) :
    ∃ ξ ∈ Ioo l h, iteratedDeriv 38 g ξ = 0 := by
  let u := s.orderEmbOfFin hs
  have hm := u.strictMono
  have hem (i) : u i ∈ s := s.orderEmbOfFin_mem hs i
  have step (i : Fin 19) : ∃ y ∈ Ioo (u i.castSucc) (u i.succ), deriv g y = 0 :=
    exists_deriv_eq_zero (hm (Fin.castSucc_lt_succ_iff.mpr le_rfl))
      (hc.mono (Set.Icc_subset_Icc (hu _ (hem _)).1 (hu _ (hem _)).2))
      ((hz _ (hem _)).trans (hz _ (hem _)).symm)
  choose y hy he using step
  have hmono : StrictMono y := by
    intro i j hij
    exact (hy i).2.trans_le ((hm.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
      (hy j).1.le)
  have hdis : Disjoint (univ.image y) d := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    have hi : y i ∈ Set.range u := by
      rw [show Set.range u = (s : Set ℝ) from s.range_orderEmbOfFin hs]
      exact hdsub ht'
    obtain ⟨k, hk⟩ := hi
    have h1 := hm.lt_iff_lt.mp ((hy i).1.trans_eq hk.symm)
    have h2 := hm.lt_iff_lt.mp (hk.trans_lt (hy i).2)
    change i.val < k.val at h1
    change k.val < i.val + 1 at h2
    omega
  let S := univ.image y ∪ d
  have hS : S.card = 37+1 := by
    unfold S
    rw [card_union_of_disjoint hdis, card_image_of_injective _ hmono.injective,
      card_univ, Fintype.card_fin, hdc]
  have hI (x) (hx : x ∈ S) : x ∈ Ioo l h := by
    rcases mem_union.mp hx with hxy | hxd
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hxy
      exact ⟨(hu _ (hem _)).1.trans_lt (hy i).1, (hy i).2.trans_le (hu _ (hem _)).2⟩
    · exact hu' _ hxd
  have hZ (x) (hx : x ∈ S) : deriv g x = 0 := by
    rcases mem_union.mp hx with hxy | hxd
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hxy
      exact he i
    · exact hz' _ hxd
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hinner : Icc (S.min' hne) (S.max' hne) ⊆ Ioo l h :=
    fun _ hx => ⟨(hI _ (min'_mem _ _)).1.trans_le hx.1,
      hx.2.trans_lt (hI _ (max'_mem _ _)).2⟩
  obtain ⟨ξ, hξ, heq⟩ := iterated_rolle (l := S.min' hne) (h := S.max' hne)
    (g := deriv g) (n := 37) (by decide)
    (fun t ht => (hd t (hinner ht)).deriv.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (hinner (Set.Ioo_subset_Icc_self ht))).deriv)
    S hS (fun t ht => ⟨min'_le _ _ ht, le_max' _ _ ht⟩) hZ
  exact ⟨ξ, hinner (Set.Ioo_subset_Icc_self hξ), by rw [iteratedDeriv_succ']; exact heq⟩

end Unified.Local19
