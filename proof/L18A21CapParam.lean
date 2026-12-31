import L18A21Amplitude

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open Literal Literal.ControlPack
theorem parameter_cap {start d raw basis n cfg m j}
    (prod : Products start d raw basis n)
    (chg : configCharges d raw basis n cfg)
    (hm : m < 5) (hj : j < 15) (k : Fin 22) {w : List ℤ} (hw : w ∈ d.param.low) :
    |Width.quantized (inputFor d n start m k.val j) w| ≤ cfg.mb := by
  have ht := congrArg (List.map (fun ys : List ℤ => (ys[j]?).getD 0))
    (fieldAt_eq prod hm k.isLt)
  simp only [List.map_map,Function.comp_def] at ht
  obtain ⟨z,hz,_,read,_⟩ := columnAt (fieldWords prod) (prod.parameter w hw) hj
    (22*m+k.val) (by omega)
  rw [ht] at read
  have row : collected (stacked d raw basis n) w ∈ ControlPack.converted d raw basis n :=
    List.mem_map.mpr ⟨w,hw,rfl⟩
  have col : decode z (22*m+k.val) ∈ readRow (22*m+k.val) (collected (stacked d raw basis n) w) :=
    List.mem_map.mpr ⟨z,List.mem_of_getElem? hz,rfl⟩
  have h := (maxBound (xs:=ControlPack.converted d raw basis n) (m:=maximum (ControlPack.converted d raw basis n))).mp
    le_rfl _ row _ (by omega) _ col
  rw [chg.2,inputFor,← read]
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)

open Unified.Local19 CertBatch CertBoxes CertDot
def paramTarget (i : Fin 35) (r : Fin 55) (j u v : ℕ) (k : Fin 22) : ℝ :=
  let g := localBox21 i
  convert2 g.U g.V (fun a b => samples (box i) V19Receipt.table j r g.U g.V a b k) u v

theorem positive_sum (i : Fin 35) (r : Fin 55) (j u v : ℕ) (a : Fin 22) :
    positiveHeight i r j a.val u v = ∑ k, ampCoeff a k * paramTarget i r j u v k := by
  unfold positiveHeight convert3 convertRow
  have e : CertConversion.unit (positivePanel r) =
      (fun j : Fin 22 => (1-Real.cos (angle 22 j))/2) := by
    funext j
    simp only [CertConversion.unit,positivePanel,Unified.Local19.node, zero_add,sub_zero,one_mul]
  rw [e]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

#print Unified.Local19.node

#print axioms parameter_cap
#print axioms positive_sum
end L18Link19
end
