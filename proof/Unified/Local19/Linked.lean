import Unified.Local19.Multiplier
import Unified.Local19.Panels

/-! Source: 25b7dffd, cert-data.tex, cert-table.tex, cert-envelope.tex.
The same table enters every transform, component, parameter node and box.
Its integer test, quadrature and kernel bounds remain upstream obligations. -/

noncomputable section
open Finset Polynomial

namespace Unified.Local19

/-- Common axes: positive panel, amplitude, global x, global β, Bernstein. -/
abbrev TableArray (α : Type) :=
  Fin 55 → Fin 22 → Fin 13 → Fin 19 → Fin 20 → α

structure SharedTable where
  entries : TableArray ℤ
  basis : TableArray ℝ
  nodal : ∀ r k i j m,
    |basis r k i j m - (entries r k i j m : ℝ) / 2 ^ 50| ≤ 2 / 10 ^ 15

variable {V X Y : Panel} {M x y v : ℝ}

def SharedTable.read (q : SharedTable) (r : Fin 55) (k : Fin 22) (c : Fin 20 → ℝ)
    (x y : ℝ) : ℝ :=
  fit2 globalX globalBeta
    (fun i j => ∑ m, c m * ((q.entries r k i j m : ℝ) / 2 ^ 50)) x y

/-- One transform of a fixed degree-19 control vector. The vector is
independent of both interpolation parameters and of the amplitude node. -/
structure Transform (q : SharedTable) (r : Fin 55) (V : Panel) (hV : V.n = 22) (M : ℝ) where
  c : Fin 20 → ℝ
  controls : ∀ m, |c m| ≤ M
  T : ℝ → ℝ → ℝ → ℝ
  kernel : ∀ k, ParameterDiscs globalX globalBeta
    (fun x y => T x y (V.point k)) (24 * M)
  contract : ∀ k i j, T (globalX.point i) (globalBeta.point j) (V.point k) =
    ∑ m, c m * q.basis r (Fin.cast hV k) i j m
  amplitude : ∀ x ∈ globalX.interval, ∀ y ∈ globalBeta.interval, AmplitudeDiscs V (T x y) M

variable {q : SharedTable} {r : Fin 55} {hV : V.n = 22}

theorem Transform.error (u : Transform q r V hV M) (hM : 0 ≤ M)
    (hx : x ∈ globalX.interval) (hy : y ∈ globalBeta.interval) (k : Fin V.n) :
    |u.T x y (V.point k) - q.read r (Fin.cast hV k) u.c x y| ≤ tableTolerance * M :=
  global_table_contraction hM (u.kernel k) u.c u.controls (q.basis r (Fin.cast hV k))
    (fun i j m => (q.entries r (Fin.cast hV k) i j m : ℝ) / 2 ^ 50)
    (u.contract k) (q.nodal r (Fin.cast hV k)) hx hy

/-- One of the fifteen scalar components in one box and one positive panel.
All unshifted terms, including J, are combined into P. The sign of each
shifted transform in R is included in the real multiplier a. -/
structure BoxComponent (q : SharedTable) (r : Fin 55) (V : Panel) (hV : V.n = 22)
    (X Y : Panel) (M : ℝ) where
  subX : X.interval ⊆ globalX.interval
  subY : Y.interval ⊆ globalBeta.interval
  P : ℝ → ℝ → ℝ[X]
  degree : ∀ x ∈ X.interval, ∀ y ∈ Y.interval, (P x y).natDegree ≤ 19
  a : ℝ → ℝ → Fin 9 → ℝ
  mass : ∀ x ∈ X.interval, ∀ y ∈ Y.interval, ∑ j, |a x y j| ≤ 12
  trans : Fin 9 → Transform q r V hV M

namespace BoxComponent

variable (d : BoxComponent q r V hV X Y M)

def value (v x y : ℝ) : ℝ :=
  (d.P x y).eval v + ∑ j, d.a x y j * (d.trans j).T x y v

def sample (x y : ℝ) (k : Fin V.n) : ℝ :=
  (d.P x y).eval (V.point k) +
    ∑ j, d.a x y j * q.read r (Fin.cast hV k) (d.trans j).c x y

def localComponent (hM : 0 ≤ M) (i : Fin X.n) (j : Fin Y.n) :
    Component V M tableTolerance where
  P := d.P (X.point i) (Y.point j)
  degree := d.degree _ (X.point_mem i) _ (Y.point_mem j)
  a := d.a (X.point i) (Y.point j)
  mass := d.mass _ (X.point_mem i) _ (Y.point_mem j)
  T k := (d.trans k).T (X.point i) (Y.point j)
  discs k := (d.trans k).amplitude _ (d.subX (X.point_mem i)) _ (d.subY (Y.point_mem j))
  data k m := q.read r (Fin.cast hV m) (d.trans k).c (X.point i) (Y.point j)
  table k := (d.trans k).error hM (d.subX (X.point_mem i)) (d.subY (Y.point_mem j))

/-- Direct interface to the stated positive-panel formula E(1.55 · 10⁻¹²).
There is no separate assumption on the final table error, on the size
2¹⁴ M of the component, or on an interpolation operator norm. -/
theorem certified_envelope (hM : 0 ≤ M)
    (ax : ∀ y ∈ Y.interval, AxisData X.interval 0.28 M (fun x => d.value v x y))
    (ay : ∀ x ∈ X.interval, AxisData Y.interval 0.8 M (d.value v x))
    (hx : x ∈ X.interval) (hy : y ∈ Y.interval) (hv : v ∈ V.interval) :
    |d.value v x y - fit2 X Y
      (fun i j => V.fit (d.sample (X.point i) (Y.point j)) v) x y| ≤
      envelope X Y M tableTolerance :=
  positive_panel_envelope hV hM (by norm_num [tableTolerance])
    (parameter_discs_of_axes hM ax ay) (d.localComponent hM) (fun _ _ => rfl) hx hy hv

end BoxComponent

end Unified.Local19
