import L06YoungSelect
import Unified.DotTakeover.PowersFull24
noncomputable section
namespace L18Link19.Direct.L06Young
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open Real Unified.Theory07 SHEUnified.Group24
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
attribute [local irreducible] Power.young Power.power?
theorem zero_cost (i : ℕ) {t a : I} {T : ℝ} (ht : Mem t T) (he : t=a) :
    ∃ x : ℝ, PowersFull.Y T (PowersFull.exponentAt i ((0:ℝ)/1000)) = (x:EReal) ∧ Mem a x := by
  subst a
  refine ⟨T,?_,ht⟩
  rw [zero_div,PowersFull.Y_at_zero]
theorem singular_cost {i j : ℕ} {t a : I} {T : ℝ} (ht : Mem t T) (hj : j≠0)
    (hs : j*(1+i)=1000) (hc : t.hi≤S) (ha : point 0=a) :
    ∃ x : ℝ, PowersFull.Y T (PowersFull.exponentAt i ((j:ℝ)/1000)) = (x:EReal) ∧ Mem a x := by
  have ht1 : T ≤ 1 := by
    have h := ht.2
    change T ≤ (t.hi:ℝ)/2^224 at h
    apply h.trans
    rw [div_le_iff₀ (by positivity)]
    have hsc : (t.hi:ℝ) ≤ (S:ℝ) := by exact_mod_cast hc
    have hs' : (S:ℝ)=2^224 := by norm_num [S]
    rw [← hs',one_mul]
    exact hsc
  have hjr : ((j:ℝ)/1000) ≠ 0 := by positivity
  have hprod : (j:ℝ)*(1+(i:ℝ))=1000 := by exact_mod_cast hs
  have heq : 1/((j:ℝ)/1000)-(i:ℝ)=1 := by
    field_simp [show (j:ℝ) ≠ 0 by exact_mod_cast hj]
    linarith only [hprod]
  refine ⟨0,?_,?_⟩
  · rw [PowersFull.exponentAt,if_neg hjr,heq,EReal.coe_one,PowersFull.Y_one,if_pos ht1,EReal.coe_zero]
  · rw [← ha]
    simpa only [Int.cast_zero] using point_ok 0
theorem interior_cost {i j : ℕ} {t a v : I} {T : ℝ} (ht : Mem t T) (hj : j≠0)
    (hb : 0<(Power.beta j).lo) (hr0 : 0<(add (youngR i j) (neg one)).lo)
    (hr : 0<(youngR i j).lo)
    (hv : Power.power? (divide t (youngR i j)) (divide (youngR i j) (add (youngR i j) (neg one))) = some v)
    (ha : mul (add (youngR i j) (neg one)) v = a) :
    ∃ x : ℝ, PowersFull.Y T (PowersFull.exponentAt i ((j:ℝ)/1000)) = (x:EReal) ∧ Mem a x := by
  let R := 1/((j:ℝ)/1000)-(i:ℝ)
  have hbmem := TangentProof.beta_mem j
  have himem : Mem (point i) (i:ℝ) := by simpa only [Int.cast_natCast] using point_ok (i:ℤ)
  have hrmem : Mem (youngR i j) R := (one_ok.quot hbmem hb).sub himem
  have hr1 : 1<R := by
    have hpos := TangentProof.mem_pos (hrmem.sub one_ok) hr0
    linarith
  have hbase := ht.quot hrmem hr
  have hpow := hrmem.quot (hrmem.sub one_ok) hr0
  have hvmem := L06PowerLite.power_sound hbase hpow hv
  have hjr : ((j:ℝ)/1000) ≠ 0 := by positivity
  refine ⟨(R-1)*(T/R)^(R/(R-1)),?_,?_⟩
  · rw [PowersFull.exponentAt,if_neg hjr,PowersFull.Y_interior T hr1]
  · rw [← ha]
    exact (hrmem.sub one_ok).mul hvmem
theorem catalog_young_mem {i j : ℕ} {t a : I} {T : ℝ}
    (ht : Mem t T) (ha : Power.young i j t = some (some a)) :
    0 < T ∧ ∃ x : ℝ, PowersFull.Y T (PowersFull.exponentAt i ((j:ℝ)/1000)) = (x:EReal) ∧ Mem a x := by
  obtain ⟨hg,h|h|h⟩ := young_selection ha
  · obtain ⟨rfl,he⟩ := h
    exact ⟨TangentProof.mem_pos ht hg,zero_cost i ht he⟩
  · obtain ⟨hj,hs,hc,he⟩ := h
    exact ⟨TangentProof.mem_pos ht hg,singular_cost ht hj hs hc he⟩
  · obtain ⟨hj,hm,hb,hr0,hr,v,hv,he⟩ := h
    exact ⟨TangentProof.mem_pos ht hg,interior_cost ht hj hb hr0 hr hv he⟩
#print axioms zero_cost
#print axioms singular_cost
#print axioms interior_cost
#print axioms catalog_young_mem
#check catalog_young_mem
end L18Link19.Direct.L06Young
