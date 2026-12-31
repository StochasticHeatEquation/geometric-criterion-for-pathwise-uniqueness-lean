import LiteralLeaf
open CertRoot Unified.Local19 Unified.Theory07.Grid
noncomputable section
namespace CertMesh
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 512

def S : ℤ := 2^224
def pair (t : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,t)
  | n+1 =>
    let q := pair t n
    (q.2,(2*(n:ℤ)+3)*t*q.2-((n:ℤ)+1)^2*S^2*q.1)
def R (t : ℤ) := (pair t 18).2
def sc (n : ℕ) : ℝ := n.factorial*(S:ℝ)^n
theorem scstep (n : ℕ) : sc (n+1) = (n+1:ℝ)*S*sc n := by
  unfold sc
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  ring
theorem Spos : (0:ℝ) < S := by unfold S; positivity

theorem pair_eval (t : ℤ) (n : ℕ) :
    ((pair t n).1:ℝ) = sc n*(rodrigues n).eval ((t:ℝ)/S) ∧
    ((pair t n).2:ℝ) = sc (n+1)*(rodrigues (n+1)).eval ((t:ℝ)/S) := by
  have hs := Spos
  induction n with
  | zero =>
    have h (x : ℝ) : (rodrigues 1).eval x = x := by
      norm_num [rodrigues,Polynomial.derivative_sub,Polynomial.derivative_pow] <;> ring
    rw [h]
    norm_num [pair,sc,rodrigues] <;> field_simp
  | succ n ih =>
    rw [pair]
    refine ⟨ih.2,?_⟩
    dsimp only
    push_cast
    rw [ih.2,ih.1,rec_eval,scstep (n+1),scstep n]
    push_cast
    field_simp
    <;> ring

def cross (u : Interval) := R u.lo * R u.hi < 0
theorem opposite (u : Interval) (h : cross u) :
    (rodrigues 19).eval (lo u)*(rodrigues 19).eval (hi u) < 0 := by
  have hs : 0 < sc 19 := by
    have hS := Spos
    unfold sc
    positivity
  have e (a : ℤ) : (R a:ℝ) = sc 19*(rodrigues 19).eval ((a:ℝ)/2^224) := by
    simpa only [R,S,Int.cast_pow,Int.cast_ofNat] using (pair_eval a 18).2
  have g : (R u.lo:ℝ)*R u.hi < 0 := by unfold cross at h; exact_mod_cast h
  rw [e,e] at g
  unfold lo hi
  by_contra! he
  have p := mul_nonneg (mul_nonneg hs.le hs.le) he
  linarith only [p,g]

def u (i : Fin 19) : Interval :=
  match i.val with
  | 0 => ⟨-26755235582138328763271679170171707334887104324183012010811388217527,-26755235582138328763271679170171707334887104324183012010811388217526⟩
  | 1 => ⟨-25887160570918285383776066853911023433530507941378682401946172271800,-25887160570918285383776066853911023433530507941378682401946172271799⟩
  | 2 => ⟨-24349034993577734359075828962888736897345964076297808903714563475257,-24349034993577734359075828962888736897345964076297808903714563475256⟩
  | 3 => ⟨-22180343262524527032923764677627633763465122979566723714776690717116,-22180343262524527032923764677627633763465122979566723714776690717115⟩
  | 4 => ⟨-19437209689777254424644096362286703250037562059200696565135979800950,-19437209689777254424644096362286703250037562059200696565135979800949⟩
  | 5 => ⟨-16190669384886652892689895868455677148208472309035334508874899894883,-16190669384886652892689895868455677148208472309035334508874899894882⟩
  | 6 => ⟨-12524802410614540133501582100778345236503963998611842910193993938091,-12524802410614540133501582100778345236503963998611842910193993938090⟩
  | 7 => ⟨-8534551251754004061201203292932096937803080326974521716352116929103,-8534551251754004061201203292932096937803080326974521716352116929102⟩
  | 8 => ⟨-4323260534076984596716224291910712911644773182821615049466518310234,-4323260534076984596716224291910712911644773182821615049466518310233⟩
  | 9 => ⟨0,0⟩
  | 10 => ⟨4323260534076984596716224291910712911644773182821615049466518310233,4323260534076984596716224291910712911644773182821615049466518310234⟩
  | 11 => ⟨8534551251754004061201203292932096937803080326974521716352116929102,8534551251754004061201203292932096937803080326974521716352116929103⟩
  | 12 => ⟨12524802410614540133501582100778345236503963998611842910193993938090,12524802410614540133501582100778345236503963998611842910193993938091⟩
  | 13 => ⟨16190669384886652892689895868455677148208472309035334508874899894882,16190669384886652892689895868455677148208472309035334508874899894883⟩
  | 14 => ⟨19437209689777254424644096362286703250037562059200696565135979800949,19437209689777254424644096362286703250037562059200696565135979800950⟩
  | 15 => ⟨22180343262524527032923764677627633763465122979566723714776690717115,22180343262524527032923764677627633763465122979566723714776690717116⟩
  | 16 => ⟨24349034993577734359075828962888736897345964076297808903714563475256,24349034993577734359075828962888736897345964076297808903714563475257⟩
  | 17 => ⟨25887160570918285383776066853911023433530507941378682401946172271799,25887160570918285383776066853911023433530507941378682401946172271800⟩
  | _ => ⟨26755235582138328763271679170171707334887104324183012010811388217526,26755235582138328763271679170171707334887104324183012010811388217527⟩

def nonzero (v : Interval) := -S < v.lo ∧ v.hi < S ∧ v.hi = v.lo+1 ∧ R v.lo*R v.hi < 0
def ok (v : Interval) :=
  (v.lo = 0 ∧ v.hi = 0 ∨ nonzero v) ∧ 0 < (CertRoot.wd v).lo
instance (v : Interval) : Decidable (nonzero v) := by unfold nonzero; infer_instance
instance (v : Interval) : Decidable (ok v) := by unfold ok; infer_instance

theorem checked : ∀ i : Fin 19, ok (u i) := by decide +kernel
theorem order : ∀ i j : Fin 19, i < j → (u i).hi < (u j).lo := by decide +kernel
theorem sep {i j : Fin 19} (h : i < j) : hi (u i) < lo (u j) := by
  unfold hi lo
  exact div_lt_div_of_pos_right (by exact_mod_cast order i j h) (by positivity)
def brackets : Brackets where
  u := u
  valid i := by
    rcases (checked i).1 with h | ⟨a,b,c,g⟩
    · exact Or.inl h
    right
    have hl : -(2:ℝ)^224 < (u i).lo := by unfold S at a; exact_mod_cast a
    have hu : ((u i).hi:ℝ) < 2^224 := by unfold S at b; exact_mod_cast b
    have he : ((u i).lo:ℝ) ≤ (u i).hi := by exact_mod_cast (show (u i).lo ≤ (u i).hi by omega)
    refine ⟨?_,?_,div_le_div_of_nonneg_right he (by positivity),opposite _ g⟩
    · unfold lo; rw [lt_div_iff₀ (by positivity),neg_one_mul]; exact hl
    · unfold hi; rw [div_lt_iff₀ (by positivity),one_mul]; exact hu
  disjoint i j h := (lt_or_gt_of_ne h).imp sep sep
  positive i := (checked i).2

def mesh (i : ℕ) : ℤ := i*2^217
def flips := (List.range 128).filter (fun i => decide (R (mesh i)*R (mesh (i+1)) < 0))
theorem signs : flips = [20,40,59,76,92,105,115,122,127] := by decide +kernel
#print axioms signs
#print axioms brackets
end CertMesh
