import Unified.Local19.ControlFamily
import Unified.Local19.AmplitudeIntegral

/-! Direct positive-panel bound in cert-envelope (25b7dffd).
The box multipliers and the tested table are inputs. The polynomial degrees,
parameter and amplitude continuations and table error all follow internally. -/

noncomputable section
open Finset

namespace Unified.Local19.BoxRow

set_option maxRecDepth 8192

variable {X Y : Panel} {M : ℝ} (p : BoxRow X Y) (f : ControlFamily M)
  (L : Legendre19) {T : TestedTable} (a : L.rule.Assembly amplitudeNode T) (r : Fin 55)

def component : BoxComponent (L.table a) r (positivePanel r) rfl X Y M where
  subX := p.subX
  subY := p.subY
  P := p.raw f
  degree x _ y _ := p.raw_degree f x y
  a x y i := -p.a x y i
  mass x hx y hy := by simpa only [abs_neg] using p.mass x hx y hy
  trans i := Legendre19.fullTransform (c := f.D i) L a r (f.boundD i)

def read (q : SharedTable) (r : Fin 55) (x y : ℝ) (k : Fin 22) :=
  (p.raw f x y).eval (amplitudeNode r k) +
    ∑ i, (-p.a x y i) * q.read r k (f.D i) x y

theorem panel_mem {v : ℝ} (hv : v ∈ (positivePanel r).interval) : v ∈ Set.Icc 0 1 := by
  have hm := (strictMono_nat_of_lt_succ edge_step).monotone
  have h0 : 0 ≤ edge 0 := by rw [edge_initial]; positivity
  exact ⟨(h0.trans (hm (Nat.zero_le r.val))).trans hv.1,
    hv.2.trans ((hm (show r.val + 1 ≤ 55 by omega)).trans_eq edge_final)⟩

theorem cert_envelope {x y v : ℝ} (hx : x ∈ X.interval) (hy : y ∈ Y.interval)
    (hv : v ∈ (positivePanel r).interval) :
    |p.value f v x y - fit2 X Y (fun i j => (positivePanel r).fit
      (p.read f (L.table a) r (X.point i) (Y.point j)) v) x y| ≤
      envelope X Y M tableTolerance := by
  have hv' := panel_mem r hv
  exact (p.component f L a r).certified_envelope ((abs_nonneg _).trans (f.boundD 0 0))
    (v := v) (fun _ => p.axisX f hv') (fun _ => p.axisY f hv') hx hy hv

end Unified.Local19.BoxRow
