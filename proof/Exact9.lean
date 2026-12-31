import Certificate4
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
namespace Initial9
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

def zn (z : ℤ) : Encl z := ⟨_,point_mem z⟩
def nn (n : ℕ) : Encl n := by simpa only [Int.cast_natCast] using zn n
def e1 : Encl 1 := ⟨_, one_mem⟩
def e0 : Encl 0 := by simpa using zn 0
def qr (r : ℚ) : Encl (r : ℝ) := by
  have hp : (0:ℤ) < ↑r.den := by exact_mod_cast r.den_pos
  have h := divInt_mem (point_mem r.num) hp
  rw [Int.cast_natCast,← Rat.cast_def] at h
  exact ⟨_,h⟩

def c (b : Box) (k i : ℕ) : ℚ := if i < 18 then (b.data[18*k+i]?.getD 0:ℤ)/(2:ℚ)^38 else 0
def liftQ (n : ℕ) (a : ℕ → ℚ) (A B : ℚ) (i : ℕ) : ℚ :=
  (((n:ℚ)-i)*(A-B*i)*a i+i*(A+B*((n:ℚ)+6-i))*a (i-1))/n
def base (a : ℕ → ℚ) := liftQ 19 (liftQ 18 a 1 0) 1 0
def first (a : ℕ → ℚ) := liftQ 19 (liftQ 18 a 0 (-1)) 1 0
def second (a : ℕ → ℚ) := liftQ 19 (liftQ 18 a 0 (-1)) 0 (-1)
def A19 (b : Box) : Fin 9 → ℕ → ℚ :=
  ![base (c b 0),
    base (c b 1),
    base (c b 2),
    base (c b 3),
    base (c b 4),
    first (c b 0),
    first (c b 2),
    first (c b 3),
    first (c b 4)]

def DA19 (b : Box) : Fin 9 → ℕ → ℚ :=
  ![first (c b 0),
    first (c b 1),
    first (c b 2),
    first (c b 3),
    first (c b 4),
    second (c b 0),
    second (c b 2),
    second (c b 3),
    second (c b 4)]

def before (b : Box) : Fin 8 → ℕ → ℚ :=
  ![first (c b 0),
    second (c b 0),
    first (c b 1),
    base (c b 3),
    first (c b 3),
    second (c b 3),
    first (c b 4),
    second (c b 4)]


def jq (b : Box) (k : Fin 8) (i : ℕ) := (19-(i:ℚ))/(i+1)*before b k (i+1)

theorem c_cast (b : Box) (k i : ℕ) : (c b k i : ℝ) = CertLiteral.c b k i := by
  unfold c CertLiteral.c
  split <;> push_cast <;> rfl

theorem l17 (a : ℕ → ℚ) (A B : ℚ) (i : ℕ) :
    (liftQ 18 a A B i : ℝ) = CertLiteral.lift17 (fun j => a j) A B i := by
  norm_num [liftQ,CertLiteral.lift17,CertSign.coef]

theorem l18 (a : ℕ → ℚ) (A B : ℚ) (i : ℕ) :
    (liftQ 19 a A B i : ℝ) = CertLiteral.lift18 (fun j => a j) A B i := by
  norm_num [liftQ,CertLiteral.lift18,CertLiteral.coefB]

theorem cast_A19 (b : Box) (j : Fin 9) (i : ℕ) :
    (A19 b j i : ℝ) = CertLiteral.A19 b j i := by
  fin_cases j <;> simp [A19,CertLiteral.A19,base,first,second,CertLiteral.base,
    CertLiteral.first,CertLiteral.second,l18,l17,c_cast]

theorem cast_DA19 (b : Box) (j : Fin 9) (i : ℕ) :
    (DA19 b j i : ℝ) = CertLiteral.DA19 b j i := by
  fin_cases j <;> simp [DA19,CertLiteral.DA19,base,first,second,CertLiteral.base,
    CertLiteral.first,CertLiteral.second,l18,l17,c_cast]

theorem cast_before (b : Box) (j : Fin 8) (i : ℕ) :
    (before b j i : ℝ) = CertLiteral.before b j i := by
  fin_cases j <;> simp [before,CertLiteral.before,base,first,second,CertLiteral.base,
    CertLiteral.first,CertLiteral.second,l18,l17,c_cast]

theorem jq_cast (b : Box) (k : Fin 8) (i : ℕ) :
    (jq b k i : ℝ) = CertLiteral.J19 b k i := by
  simp [jq,CertLiteral.J19,CertLiteral.quot,cast_before]

def rawB (b : Box) (q : Q) (i : Fin 20) : Encl (B b (key q) i.val) := by
  cases q with
  | inl j =>
    change Encl (B b j.val i.val)
    rw [B,dif_pos j.isLt,← cast_A19]
    exact qr _
  | inr j =>
    change Encl (B b (9+j.val) i.val)
    rw [B,dif_neg (by omega : ¬9+j.val<9),dif_pos (by omega : 9+j.val<17),← jq_cast]
    exact qr _
def rawD (b : Box) (j : Fin 9) (i : Fin 20) : Encl (d b j.val i.val) := by
  rw [d,dif_pos j.isLt,← cast_DA19]
  exact qr _
end Initial9
