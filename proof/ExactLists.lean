import Literal
noncomputable section
namespace CertLiteral
open CertSign CertBoxes
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def c (b : Box) (k i : ℕ) : ℝ := if i < 18 then (b.data[18*k+i]?.getD 0:ℤ)/ (2:ℝ)^38 else 0
theorem cJ (b : Box) : c b 3 = ctrl b := by
  funext i
  unfold c ctrl J
  split <;> simp
def A19 (b : Box) : Fin 9 → ℕ → ℝ :=
  ![base (c b 0),
    base (c b 1),
    base (c b 2),
    base (c b 3),
    base (c b 4),
    first (c b 0),
    first (c b 2),
    first (c b 3),
    first (c b 4)]

def DA19 (b : Box) : Fin 9 → ℕ → ℝ :=
  ![first (c b 0),
    first (c b 1),
    first (c b 2),
    first (c b 3),
    first (c b 4),
    second (c b 0),
    second (c b 2),
    second (c b 3),
    second (c b 4)]

def Afun (b : Box) : Fin 9 → ℝ → ℝ :=
  ![poly (c b 0),
    poly (c b 1),
    poly (c b 2),
    poly (c b 3),
    poly (c b 4),
    D (poly (c b 0)),
    D (poly (c b 2)),
    D (poly (c b 3)),
    D (poly (c b 4))]

def before (b : Box) : Fin 8 → ℕ → ℝ :=
  ![first (c b 0),
    second (c b 0),
    first (c b 1),
    base (c b 3),
    first (c b 3),
    second (c b 3),
    first (c b 4),
    second (c b 4)]

def numerator (b : Box) : Fin 8 → ℝ → ℝ :=
  ![D (poly (c b 0)),
    D (D (poly (c b 0))),
    D (poly (c b 1)),
    poly (c b 3),
    D (poly (c b 3)),
    D (D (poly (c b 3))),
    D (poly (c b 4)),
    D (D (poly (c b 4)))]

def J19 (b : Box) (k : Fin 8) := quot (before b k)

theorem A_spec (b : Box) (k : Fin 9) :
    eval (A19 b k) = Afun b k ∧ eval (DA19 b k) = D (Afun b k) := by
  fin_cases k <;> simp [A19, DA19, Afun, (three _).1,(three _).2.1,(three _).2.2]

theorem numerator_spec (b : Box) (k : Fin 8) :
    eval (before b k) = numerator b k := by
  fin_cases k <;> simp [before,numerator,(three _).1,(three _).2.1,(three _).2.2]

theorem before_zero (i : ℕ) (hi : i < 35) (k : Fin 8) : before (box i) k 0 = 0 := by
  have h : c (box i) 3 0 = 0 := by rw [cJ];simp [ctrl,(signed i hi).1]
  fin_cases k <;> simp [before,first,second,base,lift18,lift17,coefB,coef,h]

theorem J_spec (i : ℕ) (hi : i < 35) (k : Fin 8) :
    Continuous (eval (J19 (box i) k)) ∧
    ∀ v : ℝ, v*eval (J19 (box i) k) v = (1-v)*numerator (box i) k v := by
  refine ⟨cont _,fun v => ?_⟩
  rw [← numerator_spec]
  exact qid _ (before_zero i hi k) v
#print axioms A_spec
#print axioms J_spec
end CertLiteral
