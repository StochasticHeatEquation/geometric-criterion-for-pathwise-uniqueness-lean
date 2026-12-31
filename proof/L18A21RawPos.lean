import L18A21RawZero

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertBoxes CertDot Literal
open Literal.ControlPack Literal.Nonzero

def PositiveInputs {i : Fin 35} (o : Origin i) : Prop :=
  ∀ (r : Fin 55) start m raw basis cfg, start % 5 = 0 → m < 5 → r.val+1 = start+m+1 →
    Products start o.s raw basis (o.b.nx*o.b.nb) →
    configCharges o.s raw basis (o.b.nx*o.b.nb) cfg → Converts cfg →
    ∀ j < 15, ∀ a < 22, ∀ u < o.b.nx, ∀ v < o.b.nb, ∀ w ys,
      o.s.param.low[u*o.b.nb+v]? = some w →
      (Cardinal.encoded (Cardinal.computed (Cardinal.nodes 22)))[a]? = some ys →
      Holds ⟨Control.amplitudeDot o.s (o.b.nx*o.b.nb) start m j w ys / Fixed.S,
        Nonzero.allowance cfg⟩ (positiveHeight i r j a u v)

theorem upper_positive {i : Fin 35} (o : Origin i) (h : PositiveInputs o) {T : Net}
    (r : Fin 55) (src : ComesFrom o (some r) T) : majorant i (some r) T := by
  intro j hj
  constructor
  intro a ha u hu v hv
  obtain ⟨hu',hv'⟩ := cell_indices o hu hv
  obtain ⟨start,m,raw,basis,cfg,hs,hm,hr,prod,chg,conv,atCell⟩ := src
  have ha' : a < 22 := by omega
  obtain ⟨w,ys,hw,hy,eq⟩ := atCell j hj a ha' u hu' v hv'
  have hh := h r start m raw basis cfg hs hm hr prod chg conv j hj a ha' u hu' v hv' w ys hw hy
  have he := Old104Semantic.old_finish_upper (j:=j) (V:=0) (extra:=0)
    hh (locked_adjust o).2.2 (by simp)
  rw [add_zero (_ + (_ - _))] at he
  rw [eq]
  exact he

theorem stamped_bounds {i : Fin 35} (o : Origin i)
    (hz : ZeroInputs o) (hp : PositiveInputs o) (q : Panels) (T : Net)
    (src : ComesFrom o q T) : majorant i q T := by
  cases q with
  | none => exact upper_zero o hz src
  | some r => exact upper_positive o hp r src

theorem raw_conclusion (table : MatrixPass V19Receipt.table)
    (plain : Direct.PlainRows) (shift : Direct.TangentRows)
    (hz : ∀ i : Fin 35, ZeroInputs (origin i))
    (hp : ∀ i : Fin 35, PositiveInputs (origin i)) : EndGoal :=
  stamped_conclusion table plain shift (fun i => stamped_bounds (origin i) (hz i) (hp i))

#print axioms upper_positive
#print axioms stamped_bounds
#print axioms raw_conclusion
end L18Link19
end
