import SHEUnified.R1.LegendreRule

/- Unordered, explicitly rescaled quadrature. The first contraction
   absorbs only the interpolation of the shifted basis factor. -/
noncomputable section
open Finset
namespace SHEUnified.R1
open Unified.Local19

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def rootPanel (a h : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ t ∈ (rodrigues 19).roots.toFinset,
    h / 2 * legendreWeight t * f (a + h / 2 * (1 + t))

/-- 90 small dyadic panels. The final 25 comprise [1,2] and
    24 consecutive panels of length 3/2. -/
def paperQuadrature (x β v : ℝ) (i : Fin 20) : ℝ :=
  (∑ j : Fin 90, rootPanel (smallLeft j) (smallLeft j)
    (fun s => kernel0 x β s * shiftedPanel.apply (shifted v i) s)) +
  ∑ j : Fin 25, rootPanel (Rule19.lastLeft j) (Rule19.lastWidth j)
    (fun s => kernel0 x β s * shifted v i s)

attribute [local irreducible] kernel0 shifted legendreWeight

theorem root_panel_eq (L : Legendre19) (a h : ℝ) (f : ℝ → ℝ) :
    rootPanel a h f = L.rule.panel a h f := by
  have he : univ.image L.t = (rodrigues 19).roots.toFinset :=
    Unified.Theory04.all_roots L.distinct L.root
  rw [rootPanel, ← he, sum_image L.distinct.injOn]
  rfl

/-- Both matrix contractions give exactly the root-set sum. -/
theorem paper_quadrature_eq (L : Legendre19) (x β v : ℝ) (i : Fin 20) :
    paperQuadrature x β v i = L.rule.discrete x β v i := by
  unfold paperQuadrature Rule19.discrete
  rw [Fintype.sum_sum_type]
  simp only [Rule19.jointWeight, Rule19.jointNode, Sum.elim_inl, Sum.elim_inr]
  rw [L.rule.first_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [root_panel_eq L, Rule19.panel, Rule19.smallWeight, Rule19.smallNode,
    Rule19.lastWeight, Rule19.lastNode, mul_assoc]

attribute [local irreducible] Rule19.discrete Rule19.direct exactBasis paperQuadrature

theorem quadrature_order_independent (L R : Legendre19) (x β v : ℝ) (i : Fin 20) :
    L.rule.discrete x β v i = R.rule.discrete x β v i :=
  (paper_quadrature_eq L x β v i).symm.trans (paper_quadrature_eq R x β v i)

/-- No caller-supplied quadrature data. The same explicit budget works
    for the entire rectangle, amplitude interval and all 20 basis indices. -/
theorem quadrature_uniform :
    (1.202 : ℝ) / 10^16 < 1 / 10^15 ∧
    ∀ x ∈ Set.Icc (1/3 : ℝ) (1633/4000), ∀ β ∈ Set.Icc (0 : ℝ) (1/2),
    ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 20,
      |exactBasis x β v i - paperQuadrature x β v i| < 1.202 / 10^16 := by
  obtain ⟨_, L, _⟩ := exact_rule
  refine ⟨by norm_num, ?_⟩
  intro x hx β hb v hv i
  rw [paper_quadrature_eq L]
  exact L.rule.quadrature_error (x := x) (β := β) (v := v) hx hb hv i
    (L.rule.direct_error (x := x) (β := β) (v := v) hx hb hv i L.normalized.gauss)

end SHEUnified.R1
end
