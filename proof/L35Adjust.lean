import L35Box
noncomputable section
namespace Old104Geometry
open CertDisc CertLiteral CertBoxes Unified.Local19 Unified.Theory06
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem ceiling (a b c : ℕ) (hb : 0 < b) (up : a ≤ c*b) (lo : (c-1)*b < a) :
    ⌈(a:ℝ)/b⌉ = (c:ℤ) := by
  have hc : 1 ≤ c := by
    by_contra! h
    rw [show c = 0 by omega, zero_mul] at up
    omega
  rw [Int.ceil_eq_iff, Int.cast_natCast,lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hc]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast up⟩

private theorem floor (a b : ℕ) (hb : 0 < b) :
    ⌊(a:ℝ)/b⌋ = ((a/b:ℕ):ℤ) := by
  rw [Int.floor_eq_iff,Int.cast_natCast,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self a b, ?_⟩
  exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))

def widen (c : Hist.Box) : ℕ := (28*3000000)^c.nx * 3200^c.nb
def upper (r : Hist.Input) (c : Hist.Box) : ℕ :=
  2^38*r.m*(32768*((hwidth r)^c.nx * 3200^c.nb +
    r.u*(vwidth r)^c.nb*(28*3000000)^c.nx)*10^14 + 12*r.u*r.v*1407*widen c)

variable {r : Hist.Input} {c : Hist.Box} {b : Box} {p : LocalBox b}

theorem envelope_eq (g : Geometry p r c) :
    2^38 * envelope p.U p.V (M b) (2/10^12) =
      (upper r c:ℝ) / ((r.q * widen c * 10^14 : ℕ):ℝ) := by
  have hq := g.valid.2.1
  rw [envelope,g.mass,g.costX,g.costY,g.hor,g.ver,g.nx,g.nb]
  unfold horizontal vertical ampTolerance upper widen
  push_cast
  rw [div_pow,div_pow]
  field_simp
  ring

theorem charge_eq (g : Geometry p r c) :
    ⌈2^38 * envelope p.U p.V (M b) (2/10^12)⌉ = (r.charge:ℤ) := by
  rw [envelope_eq g]
  have hq := g.valid.2.1
  have hv := g.valid.2.2.2.2.2.2.2.2.2.2
  exact ceiling _ _ _ (by unfold widen; positivity) hv.1 hv.2.1

theorem deduction_eq (g : Geometry p r c) :
    ⌊2^38 * 12 * M b * p.U.cost * p.V.cost * 7 * 45 / 10^14⌋ = (r.deduction:ℤ) := by
  have eq : r.deduction = (2^38*12*r.m*r.u*r.v*315)/(r.q*10^14) :=
    g.valid.2.2.2.2.2.2.2.2.2.2.2.2
  have hq : 0 < r.q := g.valid.2.1
  rw [eq,← floor _ _ (by positivity),g.mass,g.costX,g.costY]
  congr 1
  push_cast
  field_simp
  ring

theorem adj_eq (g : Geometry p r c) :
    CertTree.adj p.U p.V (M b) = (r.charge:ℤ) - r.deduction := by
  rw [CertTree.adj,charge_eq g,deduction_eq g]

#print axioms envelope_eq
#print axioms charge_eq
#print axioms deduction_eq
#print axioms adj_eq
end Old104Geometry
end
