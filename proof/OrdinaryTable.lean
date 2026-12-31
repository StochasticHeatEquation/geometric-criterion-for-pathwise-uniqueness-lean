import SHEUnified.R1.MatrixTable
import SHEUnified.R1.PaperKernel
import Unified.Local19.BoxEnvelope

noncomputable section
open Unified.Local19 SHEUnified.R1
namespace CertOrdinary
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem paper_table {D : TableArray ℤ} (hD : MatrixPass D)
    (r : Fin 55) (k : Fin 22) (c : Fin 20 → ℝ) {M x β : ℝ}
    (hc : ∀ i, |c i| ≤ M) (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β - readColumns D r k c x β| ≤
      1.55 / 10^12 * M := by
  rw [paper_transform19 c (amplitude_mem r k) hx hb]
  exact matrix_table_bound hD r k c hc hx hb

theorem tested_table (L : Legendre19) {T : TestedTable}
    (a : L.rule.Assembly amplitudeNode T) (r : Fin 55) (k : Fin 22)
    (c : Fin 20 → ℝ) {M x β : ℝ} (hc : ∀ i, |c i| ≤ M)
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    |paperTransform (N := 19) c (amplitudeNode r k) x β -
      readColumns (T.block.table T.z) r k c x β| ≤ 1.55 / 10^12 * M :=
  paper_table (matrix_pass_of_assembly L a) r k c hc hx hb

variable {X Y : Panel} {M : ℝ} (p : BoxRow X Y) (f : ControlFamily M)

def matrixComponent {D : TableArray ℤ} (hD : MatrixPass D) (r : Fin 55) :
    BoxComponent (matrixTable hD) r (positivePanel r) rfl X Y M where
  subX := p.subX
  subY := p.subY
  P := p.raw f
  degree x _ y _ := p.raw_degree f x y
  a x y i := -p.a x y i
  mass x hx y hy := by simpa only [abs_neg] using p.mass x hx y hy
  trans i := matrixTransform hD r (f.D i) (f.boundD i)

theorem matrix_envelope {D : TableArray ℤ} (hD : MatrixPass D) (r : Fin 55)
    {x β v : ℝ} (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : v ∈ (positivePanel r).interval) :
    |p.value f v x β - fit2 X Y (fun i j => (positivePanel r).fit
      (p.read f (matrixTable hD) r (X.point i) (Y.point j)) v) x β| ≤
      envelope X Y M tableTolerance := by
  have hv' := BoxRow.panel_mem r hv
  exact (matrixComponent p f hD r).certified_envelope ((abs_nonneg _).trans (f.boundD 0 0))
    (v := v) (fun _ => p.axisX f hv') (fun _ => p.axisY f hv') hx hb hv

theorem zero_envelope {x β v variation : ℝ} (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    (hv : |p.value f v x β - p.value f 0 x β| ≤ variation) :
    |p.value f v x β - fit2 X Y (fun i j => p.value f 0 (X.point i) (Y.point j)) x β| ≤
      variation + envelope X Y M tableTolerance := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (f.boundD 0 0)
  have h := zero_panel_envelope hm (p.discs f (v := 0) ⟨le_rfl,zero_le_one⟩) hx hb hv
  refine h.trans (add_le_add le_rfl (le_add_of_nonneg_right ?_))
  unfold Panel.cost ampTolerance tableTolerance
  positivity

end CertOrdinary

#check CertOrdinary.paper_table
#print axioms CertOrdinary.paper_table

#check CertOrdinary.tested_table
#print axioms CertOrdinary.tested_table

#check CertOrdinary.matrix_envelope
#print axioms CertOrdinary.matrix_envelope

#check CertOrdinary.zero_envelope
#print axioms CertOrdinary.zero_envelope
