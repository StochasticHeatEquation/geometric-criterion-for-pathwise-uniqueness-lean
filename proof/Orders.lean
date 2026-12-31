import ExactM
import Application
noncomputable section
namespace CertLiteral
open CertBoxes CertZero Unified.Theory06 Unified.Local19 SHEUnified.R1 CertOrdinary
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def X (b : Box) := (((Xhi b:ℝ)-Xlo b)/3000000)/1.12
def Y (b : Box) := (((b.hi:ℝ)-b.lo)/1000)/3.2
def Good (c z : ℝ) (n : ℕ) := 3 ≤ n ∧ n ≤ 16 ∧ c*z^n ≤ 1/10^6
theorem chooseOrder (c z : ℝ) (h : c*z^16 ≤ 1/10^6) :
    ∃ n, IsLeast {k | Good c z k} n := by
  classical
  have e : ∃ n, Good c z n := ⟨16,by decide,le_rfl,h⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ hk => Nat.find_min' e hk⟩
theorem orders (i : ℕ) (hi : i < 35) :
    ∃ nx ny, IsLeast {k | Good (32768*M (box i)) (X (box i)) k} nx ∧
      IsLeast {k | Good (6*32768*M (box i)) (Y (box i)) k} ny := by
  obtain ⟨a,b⟩ := exact_order16 i hi
  obtain ⟨x,hx⟩ := chooseOrder _ _ a
  obtain ⟨y,hy⟩ := chooseOrder _ _ b
  exact ⟨x,y,hx,hy⟩

theorem bern (a : ℕ → ℝ) (v : ℝ) :
    bernsteinValue (N := 19) (at19 a) v = eval a v := by
  rw [value_curve,binomial]
  unfold eval CertSign.basis
  apply Finset.sum_congr rfl
  intro i _
  unfold basis
  ring

theorem literal_R (b : Box) (k : Fin 9) (v x β : ℝ) :
    bernsteinValue (N := 19) (at19 (A19 b k)) v -
      paperTransform (N := 19) (at19 (DA19 b k)) v x β =
    Afun b k v - ∫ s in Set.Ioi (0:ℝ), paperKernel x β s *
      ((1-v+v*Real.exp s)⁻¹^6 * CertSign.D (Afun b k) (v*Real.exp s/(1-v+v*Real.exp s))) := by
  rw [bern,(A_spec b k).1]
  unfold paperTransform paperShift
  simp_rw [bern,(A_spec b k).2]
#print axioms orders
#print axioms literal_R
end CertLiteral
