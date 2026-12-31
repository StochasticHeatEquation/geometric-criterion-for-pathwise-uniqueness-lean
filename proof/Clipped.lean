import DiscLift
open CertStream CertBoxes CertLiteral Unified.Local19 SHEUnified.R1 Set
noncomputable section
namespace CertDisc
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
structure LocalBox (b : Box) where
  U : Panel
  V : Panel
  ulo : U.lo = (Xlo b:ℝ)/3000000
  uhi : U.hi = (Xhi b:ℝ)/3000000
  vlo : V.lo = (b.lo:ℝ)/1000
  vhi : V.hi = (b.hi:ℝ)/1000
  minX : IsLeast {k | Good (32768*M b) (X b) k} U.n
  minY : IsLeast {k | Good (6*32768*M b) (Y b) k} V.n

theorem instance_exists (i : ℕ) (hi : i < 35) : Nonempty (LocalBox (box i)) := by
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [guards,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,hx,hy,_⟩ := h.1.1
  have ax : (Xlo (box i):ℝ) < Xhi (box i) := by exact_mod_cast hx
  have ay : ((box i).lo:ℝ) < (box i).hi := by exact_mod_cast hy
  obtain ⟨a,b,ha,hb⟩ := orders i hi
  have xa : 3 ≤ a := ha.1.1
  have yb : 3 ≤ b := hb.1.1
  exact ⟨⟨⟨_,_,a,div_lt_div_of_pos_right ax (show (0:ℝ)<3000000 by norm_num),by omega⟩,
    ⟨_,_,b,div_lt_div_of_pos_right ay (show (0:ℝ)<1000 by norm_num),by omega⟩,
    rfl,rfl,rfl,rfl,ha,hb⟩⟩

variable {i : ℕ} (hi : i < 35) (p : LocalBox (box i))
theorem mem {x y : ℝ} :
    x ∈ p.U.interval ∧ y ∈ p.V.interval ↔ CertSign.InBox (box i) x y := by
  simp only [Panel.interval,mem_Icc,p.ulo,p.uhi,p.vlo,p.vhi,CertSign.InBox]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

include hi in
theorem close (j : ℕ) (hj : j < 15) : Discs p.U p.V j := by
  have hX : p.U.interval ⊆ globalX.interval := fun _ hx =>
    (CertSign.domain i hi ((mem p).mp ⟨hx,show p.V.lo ∈ p.V.interval from ⟨le_rfl,p.V.lt.le⟩⟩)).1
  have hY : p.V.interval ⊆ globalBeta.interval := fun _ hy =>
    (CertSign.domain i hi ((mem p).mp ⟨show p.U.lo ∈ p.U.interval from ⟨le_rfl,p.U.lt.le⟩,hy⟩)).2
  rcases (signed i hi).2.1 with h|h
  · apply discs (r := false) hX hY _ j hj
    intro x hx
    have hu := hx.2
    rw [p.uhi] at hu
    have e : (Xhi (box i):ℝ) ≤ 1200000 := by exact_mod_cast h
    change x ≤ 2/5
    linarith
  · apply discs (r := true) hX hY _ j hj
    intro x hx
    have hl := hx.1
    rw [p.ulo] at hl
    have e : (1200000:ℝ) ≤ Xlo (box i) := by exact_mod_cast h
    change 2/5 ≤ x
    linarith

include hi in
theorem full_positive {D : TableArray ℤ} (hD : CertDown.Test D)
    (j : ℕ) (hj : j < 15) (r : Fin 55) {v x β : ℝ}
    (h : CertSign.InBox (box i) x β) (hv : v ∈ (positivePanel r).interval) :
    |CertStream.row (box i) j v x β - fit2 p.U p.V (fun k l => (positivePanel r).fit
      (samples (box i) D j r p.U p.V k l) v) x β| ≤
      envelope p.U p.V (M (box i)) tableTolerance :=
  envelope_actual _ hj (resolved hj (close hi p j hj)) hD r ((mem p).mpr h).1 ((mem p).mpr h).2 hv

include hi in
theorem full_zero (j : ℕ) (hj : j < 15) {v x β : ℝ}
    (h : CertSign.InBox (box i) x β) (hv : 0 ≤ v) (hu : v ≤ 1/2^30) :
    |CertStream.row (box i) j v x β - fit2 p.U p.V
      (fun k l => CertStream.row (box i) j 0 (p.U.point k) (p.V.point l)) x β| ≤
      allowance (box i) j + envelope p.U p.V (M (box i)) tableTolerance :=
  envelope_zero i hi hj (resolved hj (close hi p j hj)) ((mem p).mpr h).1 ((mem p).mpr h).2 hv hu
#print axioms instance_exists
#print axioms close
#print axioms full_positive
#print axioms full_zero
end CertDisc
