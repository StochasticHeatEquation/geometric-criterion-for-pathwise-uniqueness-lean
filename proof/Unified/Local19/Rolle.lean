import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Finset.Sort

/-! Source: 25b7dffd, cert-chebyshev-proof.tex, repeated Rolle step.
The first application can use endpoints. Every subsequent zero lies
strictly between two earlier zeros and hence in the open interval. -/

open Set

namespace Unified.Local19

private theorem rolle_sorted {l h : ℝ} (n : ℕ) (g : ℝ → ℝ) (u : Fin (n + 1) → ℝ)
    (hu : StrictMono u) (hs : ∀ i, u i ∈ Icc l h)
    (hz : ∀ i, g (u i) = 0)
    (hc : ∀ i j, ContinuousOn g (Icc (u i) (u j)))
    (hd : ∀ x ∈ Ioo l h, AnalyticAt ℝ g x)
    (hbase : n = 0 → ∀ i, u i ∈ Ioo l h) :
    ∃ ξ ∈ Ioo l h, iteratedDeriv n g ξ = 0 := by
  induction n generalizing g with
  | zero => exact ⟨u 0, hbase rfl 0, by simpa using hz 0⟩
  | succ n ih =>
    have step (i : Fin (n + 1)) : ∃ x ∈ Ioo (u i.castSucc) (u i.succ), deriv g x = 0 :=
      exists_deriv_eq_zero (hu (Fin.castSucc_lt_succ_iff.mpr le_rfl)) (hc _ _)
        ((hz _).trans (hz _).symm)
    choose v hv hvz using step
    have hv' (i) : v i ∈ Ioo l h :=
      ⟨(hs _).1.trans_lt (hv i).1, (hv i).2.trans_le (hs _).2⟩
    have hvmono : StrictMono v := by
      intro i j hij
      exact (hv i).2.trans_le ((hu.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
        (hv j).1.le)
    rw [iteratedDeriv_succ']
    refine ih (deriv g) v hvmono (fun i => Ioo_subset_Icc_self (hv' i)) hvz ?_
      (fun x hx => (hd x hx).deriv) (fun _ => hv')
    intro i j x hx
    exact (hd x ⟨(hv' i).1.trans_le hx.1, hx.2.trans_lt (hv' j).2⟩).deriv.continuousAt.continuousWithinAt

/-- The extra interpolation point need not sit to the left or to the right
of the nodes. Sorting all distinct zeros handles every insertion position. -/
theorem iterated_rolle {l h : ℝ} {g : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (hc : ContinuousOn g (Icc l h)) (hd : ∀ x ∈ Ioo l h, AnalyticAt ℝ g x)
    (s : Finset ℝ) (hs : s.card = n + 1) (hu : ∀ x ∈ s, x ∈ Icc l h)
    (hz : ∀ x ∈ s, g x = 0) : ∃ ξ ∈ Ioo l h, iteratedDeriv n g ξ = 0 := by
  have hem (i) := s.orderEmbOfFin_mem hs i
  refine rolle_sorted n g (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono
    (fun i => hu _ (hem i)) (fun i => hz _ (hem i)) ?_ hd (fun e => (hn.ne' e).elim)
  exact fun i j => hc.mono (Icc_subset_Icc (hu _ (hem i)).1 (hu _ (hem j)).2)

end Unified.Local19
