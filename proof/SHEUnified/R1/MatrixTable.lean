import SHEUnified.R1.LegendreRule
import Unified.Local19.AmplitudeIntegral

/- The analytic table implication is independent of the encoding
   of the signed edits in the particular certificate instance. -/
noncomputable section
open Finset
namespace SHEUnified.R1
open Unified.Local19
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 512

/-- The matrix portion of the table test. The four families of interval
    operands and their width and endpoint bounds are those of Inputs.
    A common enumeration is used at all 5,977,400 entries. -/
def MatrixPass (D : TableArray ℤ) : Prop :=
  ∃ (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0)
    (hi : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1),
    ∀ r k j l i,
      ∃ d : (orderedRule t ht hr hi).rule.Inputs (globalX.point j)
          (globalBeta.point l) (amplitudeNode r k) i,
        |center d.left d.F - 2^398 * D r k j l i| + d.post.cost 507 < 2^398

/-- In particular, the existing concrete test interface implies this
    condition, without changing the parameter/basis axis order. -/
theorem matrix_pass_of_assembly (L : Legendre19) {T : TestedTable}
    (a : L.rule.Assembly amplitudeNode T) :
    MatrixPass (T.block.table T.z) := by
  refine ⟨L.t, L.distinct, L.root, L.interior, ?_⟩
  intro r k j l i
  refine ⟨a.data r k j l i, ?_⟩
  have h := T.guard r k i j l
  rw [a.matchZ r k j l i, a.matchErr r k j l i] at h
  exact h

attribute [local irreducible] Rule19.discrete exactBasis polyTransform

theorem matrix_nodal {D : TableArray ℤ} (hD : MatrixPass D)
    (r : Fin 55) (k : Fin 22) (j : Fin 13) (l : Fin 19) (i : Fin 20) :
    |basisNodes r k j l i - (D r k j l i : ℝ) / 2^50| ≤ 2 / 10^15 := by
  obtain ⟨t, ht, hr, hi, h⟩ := hD
  let L := orderedRule t ht hr hi
  obtain ⟨d, hd⟩ := h r k j l i
  exact table_nodal (y := basisNodes r k j l i)
    (q := L.rule.discrete (globalX.point j) (globalBeta.point l) (amplitudeNode r k) i)
    d.encloses hd (L.cert_quadrature (x := globalX.point j) (β := globalBeta.point l)
      (v := amplitudeNode r k) (globalX.point_mem j) (globalBeta.point_mem l)
      (amplitude_mem r k) i).le

def matrixTable {D : TableArray ℤ} (hD : MatrixPass D) : SharedTable where
  entries := D
  basis := basisNodes
  nodal := matrix_nodal hD

private theorem fit_contract (p : Panel) (c : Fin 20 → ℝ)
    (d : Fin p.n → Fin 20 → ℝ) (u : ℝ) :
    p.fit (fun j => ∑ i, c i * d j i) u =
      ∑ i, c i * p.fit (fun j => d j i) u := by
  simp only [Panel.fit_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- First fit each basis column globally, then contract. -/
def readColumns (D : TableArray ℤ) (r : Fin 55) (k : Fin 22)
    (c : Fin 20 → ℝ) (x β : ℝ) : ℝ :=
  ∑ i, c i * fit2 globalX globalBeta
    (fun j l => (D r k j l i : ℝ) / 2^50) x β

theorem read_columns_eq (q : SharedTable) (r : Fin 55) (k : Fin 22)
    (c : Fin 20 → ℝ) (x β : ℝ) :
    readColumns q.entries r k c x β = q.read r k c x β := by
  unfold readColumns SharedTable.read fit2
  symm
  have he (j : Fin globalX.n) :
      globalBeta.fit (fun l => ∑ i, c i * ((q.entries r k j l i : ℝ) / 2^50)) β =
      ∑ i, c i * globalBeta.fit (fun l => (q.entries r k j l i : ℝ) / 2^50) β :=
    fit_contract globalBeta c (fun l i => (q.entries r k j l i : ℝ) / 2^50) β
  simp_rw [he]
  exact fit_contract globalX c
    (fun j i => globalBeta.fit (fun l => (q.entries r k j l i : ℝ) / 2^50) β) x

def matrixTransform {D : TableArray ℤ} (hD : MatrixPass D)
    (r : Fin 55) (c : Fin 20 → ℝ) {M : ℝ} (hc : ∀ i, |c i| ≤ M) :
    Transform (matrixTable hD) r (positivePanel r) rfl M where
  c := c
  controls := hc
  T := polyTransform c
  kernel k := polyTransform_discs (amplitude_mem r k) c hc
  amplitude _ hx _ hy := polyTransform_amplitude c r hc hx hy
  contract k j l := polyTransform_eq c (globalX.point_mem j) (globalBeta.point_mem l)
    (amplitude_mem r k)

/-- Uniform in all real parameters and bounded controls. The table is
    any integer tensor passing the matrix comparisons, with valid
    interval operands. No BlockOne serialization is assumed. -/
theorem matrix_table_bound {D : TableArray ℤ} (hD : MatrixPass D)
    (r : Fin 55) (k : Fin 22) (c : Fin 20 → ℝ) {M x β : ℝ}
    (hc : ∀ i, |c i| ≤ M) (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval) :
    |polyTransform c x β (amplitudeNode r k) - readColumns D r k c x β| ≤
      1.55 / 10^12 * M := by
  change |polyTransform c x β (amplitudeNode r k) -
    readColumns (matrixTable hD).entries r k c x β| ≤ tableTolerance * M
  rw [read_columns_eq]
  exact (matrixTransform hD r c hc).error ((abs_nonneg _).trans (hc 0)) hx hy k

end SHEUnified.R1
end
