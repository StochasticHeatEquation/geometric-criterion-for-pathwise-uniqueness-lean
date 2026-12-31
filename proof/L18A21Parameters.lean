import L18A21CapParam
import L18A21Consumer

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open Literal CertDot
open Literal.ControlPack Literal.Nonzero

def ParameterInputs {i : Fin 35} (o : Origin i) : Prop :=
  ∀ (r : Fin 55) start m raw basis, start % 5 = 0 → m < 5 → r.val+1 = start+m+1 →
    Products start o.s raw basis (o.b.nx*o.b.nb) →
    ∀ j < 15, ∀ u < o.b.nx, ∀ v < o.b.nb, ∀ w,
      o.s.param.low[u*o.b.nb+v]? = some w →
      ∀ k : Fin 22, Holds ⟨Width.quantized (inputFor o.s (o.b.nx*o.b.nb) start m k.val j) w,
        parameterCharge o.s raw basis globalSize (o.b.nx*o.b.nb)⟩
        (paramTarget i r j u v k)

theorem amplitude_complete {i : Fin 35} (o : Origin i) (h : ParameterInputs o) :
    PositiveInputs o := by
  intro r start m raw basis cfg hs hm hr prod chg conv j hj a ha u hu v hv w ys hw hy
  have h1 := read_amplitude conv ⟨a,ha⟩ ys hy
  have h2 := h r start m raw basis hs hm hr prod j hj u hu v hv w hw
  rw [← chg.1] at h2
  have hc := parameter_cap prod chg hm hj
  rw [positive_sum i r j u v ⟨a,ha⟩]
  exact Old104Adapter.old_final_dot (fun k => (h1 k).1) h2 (fun k => (h1 k).2)
    (fun k => hc k (List.mem_of_getElem? hw))

theorem original_from_cells (bundle : Application ∧ MatrixPass V19Receipt.table)
    (catalog : Direct.CatalogRest) (shift : Direct.TangentRows)
    (hz : ∀ i : Fin 35, ZeroInputs (origin i))
    (hp : ∀ i : Fin 35, ParameterInputs (origin i)) : EndGoal :=
  consumer104 bundle catalog shift hz (fun i => amplitude_complete (origin i) (hp i))

#print axioms amplitude_complete
#print axioms original_from_cells
end L18Link19
end
