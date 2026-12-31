import Unified.Joint104.Scalar

-- Quadrature
namespace Joint104.Literal.Fixed

/-- Consecutive scaled Legendre polynomials. Entry k is k! S^k P_k(x/S). -/
def legendre (x : Int) : Nat → Int × Int
  | 0 => (1,x)
  | n+1 =>
    let (a,b) := legendre x n
    let k := (n:Int)+2
    (b,(2*k-1)*x*b-(k-1)^2*S*S*a)

def eval19 (x : Int) := (legendre x 18).2

def bracket (a b : Int) := decide (eval19 a * eval19 b < 0)

def mesh (k : Nat) := (k:Int)*(S/128)

def starts := (List.range 128).filter (fun i => bracket (mesh i) (mesh (i+1)))

def refineOnce (a b : Int) : Int × Int :=
  let m := (a+b)/2
  if eval19 a * eval19 m > 0 then (m,b) else (a,m)

def bisect (a b : Int) : Nat → Int × Int
  | 0 => (a,b)
  | k+1 => let (l,r) := bisect a b k; refineOnce l r

def node (i : Nat) : I :=
  let (a,b) := bisect (mesh i) (mesh (i+1)) 217
  ⟨a,b⟩

def Good (i : Nat) : Prop :=
  mesh i ≤ (node i).lo ∧ (node i).hi ≤ mesh (i+1) ∧
  (node i).hi = (node i).lo + 1 ∧ eval19 (node i).lo * eval19 (node i).hi < 0

instance (i : Nat) : Decidable (Good i) := by unfold Good; infer_instance
theorem nine : starts.length = 9 := by decide +kernel
#print axioms nine
end Joint104.Literal.Fixed

-- Polynomial
namespace Joint104.Literal.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem e2 (x : Int) : (legendre x 1).2 = (3)*S^0*x^2 + (-1)*S^2*x^0 := by
  simp [legendre]
  grind
theorem e3 (x : Int) : (legendre x 2).2 = (15)*S^0*x^3 + (-9)*S^2*x^1 := by
  simp [legendre]
  grind
theorem e4 (x : Int) : (legendre x 3).2 = (105)*S^0*x^4 + (-90)*S^2*x^2 + (9)*S^4*x^0 := by
  change (7:Int)*x*(legendre x 2).2 - 3^2*S*S*(legendre x 1).2 = _
  rw [e3, e2]
  grind
theorem e5 (x : Int) : (legendre x 4).2 = (945)*S^0*x^5 + (-1050)*S^2*x^3 + (225)*S^4*x^1 := by
  change (9:Int)*x*(legendre x 3).2 - 4^2*S*S*(legendre x 2).2 = _
  rw [e4, e3]
  grind
theorem e6 (x : Int) : (legendre x 5).2 = (10395)*S^0*x^6 + (-14175)*S^2*x^4 + (4725)*S^4*x^2 + (-225)*S^6*x^0 := by
  change (11:Int)*x*(legendre x 4).2 - 5^2*S*S*(legendre x 3).2 = _
  rw [e5, e4]
  grind
theorem e7 (x : Int) : (legendre x 6).2 = (135135)*S^0*x^7 + (-218295)*S^2*x^5 + (99225)*S^4*x^3 + (-11025)*S^6*x^1 := by
  change (13:Int)*x*(legendre x 5).2 - 6^2*S*S*(legendre x 4).2 = _
  rw [e6, e5]
  grind
theorem e8 (x : Int) : (legendre x 7).2 = (2027025)*S^0*x^8 + (-3783780)*S^2*x^6 + (2182950)*S^4*x^4 + (-396900)*S^6*x^2 + (11025)*S^8*x^0 := by
  change (15:Int)*x*(legendre x 6).2 - 7^2*S*S*(legendre x 5).2 = _
  rw [e7, e6]
  grind
theorem e9 (x : Int) : (legendre x 8).2 = (34459425)*S^0*x^9 + (-72972900)*S^2*x^7 + (51081030)*S^4*x^5 + (-13097700)*S^6*x^3 + (893025)*S^8*x^1 := by
  change (17:Int)*x*(legendre x 7).2 - 8^2*S*S*(legendre x 6).2 = _
  rw [e8, e7]
  grind
theorem e10 (x : Int) : (legendre x 9).2 = (654729075)*S^0*x^10 + (-1550674125)*S^2*x^8 + (1277025750)*S^4*x^6 + (-425675250)*S^6*x^4 + (49116375)*S^8*x^2 + (-893025)*S^10*x^0 := by
  change (19:Int)*x*(legendre x 8).2 - 9^2*S*S*(legendre x 7).2 = _
  rw [e9, e8]
  grind
theorem e11 (x : Int) : (legendre x 10).2 = (13749310575)*S^0*x^11 + (-36010099125)*S^2*x^9 + (34114830750)*S^4*x^7 + (-14047283250)*S^6*x^5 + (2341213875)*S^8*x^3 + (-108056025)*S^10*x^1 := by
  change (21:Int)*x*(legendre x 9).2 - 10^2*S*S*(legendre x 8).2 = _
  rw [e10, e9]
  grind
theorem e12 (x : Int) : (legendre x 11).2 = (316234143225)*S^0*x^12 + (-907454497950)*S^2*x^10 + (972272676375)*S^4*x^8 + (-477607630500)*S^6*x^6 + (105354624375)*S^8*x^4 + (-8428369950)*S^10*x^2 + (108056025)*S^12*x^0 := by
  change (23:Int)*x*(legendre x 10).2 - 11^2*S*S*(legendre x 9).2 = _
  rw [e11, e10]
  grind
theorem e13 (x : Int) : (legendre x 12).2 = (7905853580625)*S^0*x^13 + (-24666263171550)*S^2*x^11 + (29492271183375)*S^4*x^9 + (-16852726390500)*S^6*x^7 + (4656674397375)*S^8*x^5 + (-547844046750)*S^10*x^3 + (18261468225)*S^12*x^1 := by
  change (25:Int)*x*(legendre x 11).2 - 12^2*S*S*(legendre x 10).2 = _
  rw [e12, e11]
  grind
theorem e14 (x : Int) : (legendre x 13).2 = (213458046676875)*S^0*x^14 + (-719432675836875)*S^2*x^12 + (949651132104675)*S^4*x^10 + (-619337694850875)*S^6*x^8 + (206445898283625)*S^8*x^6 + (-32596720781625)*S^10*x^4 + (1917454163625)*S^12*x^2 + (-18261468225)*S^14*x^0 := by
  change (27:Int)*x*(legendre x 12).2 - 13^2*S*S*(legendre x 11).2 = _
  rw [e13, e12]
  grind
theorem e15 (x : Int) : (legendre x 14).2 = (6190283353629375)*S^0*x^15 + (-22413094901071875)*S^2*x^13 + (32374470412659375)*S^4*x^11 + (-23741278302616875)*S^6*x^9 + (9290065422763125)*S^8*x^7 + (-1858013084552625)*S^10*x^5 + (162983603908125)*S^12*x^3 + (-4108830350625)*S^14*x^1 := by
  change (29:Int)*x*(legendre x 13).2 - 14^2*S*S*(legendre x 12).2 = _
  rw [e14, e13]
  grind
theorem e16 (x : Int) : (legendre x 15).2 = (191898783962510625)*S^0*x^16 + (-742834002435525000)*S^2*x^14 + (1165480934855737500)*S^4*x^12 + (-949651132104675000)*S^6*x^10 + (427343009447103750)*S^8*x^8 + (-104048732734947000)*S^10*x^6 + (12386753897017500)*S^12*x^4 + (-558800927685000)*S^14*x^2 + (4108830350625)*S^16*x^0 := by
  change (31:Int)*x*(legendre x 14).2 - 15^2*S*S*(legendre x 13).2 = _
  rw [e15, e14]
  grind
theorem e17 (x : Int) : (legendre x 16).2 = (6332659870762850625)*S^0*x^17 + (-26098234618901445000)*S^2*x^15 + (44198623144913737500)*S^4*x^13 + (-39626351785095075000)*S^6*x^11 + (20180086557224343750)*S^8*x^9 + (-5811864928480611000)*S^10*x^7 + (884414228247049500)*S^12*x^5 + (-60164233214085000)*S^14*x^3 + (1187451971330625)*S^16*x^1 := by
  change (33:Int)*x*(legendre x 15).2 - 16^2*S*S*(legendre x 14).2 = _
  rw [e16, e15]
  grind
theorem e18 (x : Int) : (legendre x 17).2 = (221643095476699771875)*S^0*x^18 + (-968896960226716145625)*S^2*x^16 + (1761630836775847537500)*S^4*x^14 + (-1723746302651635762500)*S^6*x^12 + (980752206681103106250)*S^8*x^10 + (-326917402227034368750)*S^10*x^8 + (61024581749046415500)*S^12*x^6 + (-5685520038731032500)*S^14*x^4 + (203054287097536875)*S^16*x^2 + (-1187451971330625)*S^18*x^0 := by
  change (35:Int)*x*(legendre x 16).2 - 17^2*S*S*(legendre x 15).2 = _
  rw [e17, e16]
  grind
theorem e19 (x : Int) : (legendre x 18).2 = (8200794532637891559375)*S^0*x^19 + (-37900969326515660990625)*S^2*x^17 + (73636168977230427067500)*S^4*x^15 + (-78098967097062574162500)*S^6*x^13 + (49126769625571619231250)*S^8*x^11 + (-18634291926940959018750)*S^10*x^9 + (4140953761542435337500)*S^12*x^7 + (-496914451385092240500)*S^14*x^5 + (27006220183972404375)*S^16*x^3 + (-428670161650355625)*S^18*x^1 := by
  change (37:Int)*x*(legendre x 17).2 - 18^2*S*S*(legendre x 16).2 = _
  rw [e18, e17]
  grind
def pos (x : Nat) : Nat := 8200794532637891559375*2^0*x^19 + 73636168977230427067500*2^896*x^15 + 49126769625571619231250*2^1792*x^11 + 4140953761542435337500*2^2688*x^7 + 27006220183972404375*2^3584*x^3
def negPart (x : Nat) : Nat := 37900969326515660990625*2^448*x^17 + 78098967097062574162500*2^1344*x^13 + 18634291926940959018750*2^2240*x^9 + 496914451385092240500*2^3136*x^5 + 428670161650355625*2^4032*x^1
theorem fastPoly (x : Nat) : eval19 x = (pos x : Int) - (negPart x : Int) := by
  unfold eval19
  rw [e19]
  simp only [pos,negPart,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,S]
  grind
#print axioms fastPoly
end Joint104.Literal.Fixed

-- Nodes
namespace Joint104.Literal.Fixed

/-- The proposed lower endpoint determines each dyadic ancestor, so no
    intermediate bisection result is trusted. -/
def ancestor (z k : Nat) : Nat × Nat :=
  let width := 2^(217-k)
  let a := (z/width)*width
  (a,a+width)

def sameSign (x y : Nat) :=
  (pos x < negPart x && pos y < negPart y) || (negPart x < pos x && negPart y < pos y)

theorem sameSign_exact (x y : Nat) :
    sameSign x y = true ↔ eval19 x * eval19 y > 0 := by
  rw [fastPoly, fastPoly]
  simp only [sameSign, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact Int.mul_pos (by omega) (by omega)
  · intro h
    by_cases q : (pos x : Int)-negPart x ≤ 0
    · have s : (pos y : Int)-negPart y < 0 := by
        apply Classical.byContradiction; intro u
        have := Int.mul_nonpos_of_nonpos_of_nonneg q (by omega : 0 ≤ (pos y : Int)-negPart y)
        omega
      have p : (pos x : Int)-negPart x ≠ 0 := by intro e; rw [e,Int.zero_mul] at h; omega
      left; omega
    · have s : (pos y : Int)-negPart y > 0 := by
        apply Classical.byContradiction; intro u
        have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (pos x : Int)-negPart x) (by omega : (pos y : Int)-negPart y ≤ 0)
        omega
      right; omega

def half (p : Nat × Nat) :=
  let m := (p.1+p.2)/2
  if sameSign p.1 m then (m,p.2) else (p.1,m)

def castPair (p : Nat × Nat) : Int × Int := (p.1,p.2)

theorem half_exact (p : Nat × Nat) :
    castPair (half p) = refineOnce p.1 p.2 := by
  have he : (((p.1+p.2)/2 : Nat) : Int) = ((p.1:Int)+p.2)/2 := by
    rw [Int.natCast_ediv, Int.natCast_add]; rfl
  simp only [half,refineOnce, sameSign_exact, ← he]
  split <;> rfl

def confirms (i z : Nat) :=
  decide (castPair (ancestor z 0) = (mesh i,mesh (i+1))) &&
  (List.range 217).all (fun k => decide (half (ancestor z k) = ancestor z (k+1))) &&
  (sameSign z z && sameSign (z+1) (z+1) && !sameSign z (z+1))

theorem confirm_sound (i z : Nat) (h : confirms i z = true) :
    bisect (mesh i) (mesh (i+1)) 217 = ((z : Int),(z : Int)+1) ∧
    eval19 z * eval19 ((z:Int)+1) < 0 := by
  simp only [confirms, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have path (k : Nat) (hk : k ≤ 217) :
      bisect (mesh i) (mesh (i+1)) k = castPair (ancestor z k) := by
    induction k with
    | zero => exact h.1.1.symm
    | succ k ih =>
      rw [bisect,ih (by omega), ← h.1.2 k hk, half_exact]
      rfl
  have last : castPair (ancestor z 217) = ((z:Int),(z:Int)+1) := by
    simp [castPair, ancestor]
  refine ⟨(path 217 (by decide)).trans last,?_⟩
  have a := h.2
  simp only [sameSign,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
             Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not] at a
  rw [← Int.natCast_succ,fastPoly,fastPoly,Nat.succ_eq_add_one]
  have neg : (pos z < negPart z ∧ negPart (z+1) < pos (z+1)) ∨
      (negPart z < pos z ∧ pos (z+1) < negPart (z+1)) := by grind
  rcases neg with h|h
  · apply Int.mul_neg_of_neg_of_pos <;> omega
  · apply Int.mul_neg_of_pos_of_neg <;> omega
end Joint104.Literal.Fixed

namespace Joint104.Literal.Fixed
#print axioms sameSign_exact
#print axioms half_exact
#print axioms confirm_sound
end Joint104.Literal.Fixed

-- Brackets
namespace Joint104.Literal.Fixed
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def z20 : Nat := 4323260534076984596716224291910712911644773182821615049466518310233
theorem root20 : confirms 20 z20 = true := by decide +kernel
def z40 : Nat := 8534551251754004061201203292932096937803080326974521716352116929102
theorem root40 : confirms 40 z40 = true := by decide +kernel
def z59 : Nat := 12524802410614540133501582100778345236503963998611842910193993938090
theorem root59 : confirms 59 z59 = true := by decide +kernel
def z76 : Nat := 16190669384886652892689895868455677148208472309035334508874899894882
theorem root76 : confirms 76 z76 = true := by decide +kernel
def z92 : Nat := 19437209689777254424644096362286703250037562059200696565135979800949
theorem root92 : confirms 92 z92 = true := by decide +kernel
def z105 : Nat := 22180343262524527032923764677627633763465122979566723714776690717115
theorem root105 : confirms 105 z105 = true := by decide +kernel
def z115 : Nat := 24349034993577734359075828962888736897345964076297808903714563475256
theorem root115 : confirms 115 z115 = true := by decide +kernel
def z122 : Nat := 25887160570918285383776066853911023433530507941378682401946172271799
theorem root122 : confirms 122 z122 = true := by decide +kernel
def z127 : Nat := 26755235582138328763271679170171707334887104324183012010811388217526
theorem root127 : confirms 127 z127 = true := by decide +kernel
def proposed : List (Nat × Nat) := [(20,z20), (40,z40), (59,z59), (76,z76), (92,z92), (105,z105), (115,z115), (122,z122), (127,z127)]
theorem quadrature_brackets :
    proposed.map Prod.fst = starts ∧
    ∀ p ∈ proposed, bisect (mesh p.1) (mesh (p.1+1)) 217 = ((p.2:Int), (p.2:Int)+1) ∧
      eval19 p.2 * eval19 ((p.2:Int)+1) < 0 := by
  constructor
  · decide +kernel
  intro p hp
  simp only [proposed, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact confirm_sound _ _ root20
  · exact confirm_sound _ _ root40
  · exact confirm_sound _ _ root59
  · exact confirm_sound _ _ root76
  · exact confirm_sound _ _ root92
  · exact confirm_sound _ _ root105
  · exact confirm_sound _ _ root115
  · exact confirm_sound _ _ root122
  · exact confirm_sound _ _ root127
#print axioms quadrature_brackets
end Joint104.Literal.Fixed

-- Weights
namespace Joint104.Literal.Fixed

def positiveNodes : List I := proposed.map fun p => ⟨p.2,(p.2:Int)+1⟩
def abscissas := positiveNodes ++ [point 0] ++ positiveNodes.map neg

def approx (x : I) : Nat → I × I
  | 0 => (point 1,x)
  | n+1 =>
    let (a,b) := approx x n
    let k := (n:Int)+2
    (b,divInt (add (mul (mul (point (2*k-1)) x) b) (neg (mul (point (k-1)) a))) k)

def weightDen (x : I) :=
  let p := (approx x 17).2
  mul (point 361) (mul p p)

def weight (x : I) :=
  divide (mul (point 2) (add (point 1) (neg (mul x x)))) (weightDen x)

def cell (i : Nat) : I × I :=
  if i ≤ 90 then
    let a := divInt (point 1) (2^(90-i))
    (a,a)
  else
    (add (point 2) (divInt (point (3*((i:Int)-91))) 2), divInt (point 3) 2)

def affineMap (i : Nat) (x w : I) : I × I :=
  let (a,d) := cell i
  (add a (divInt (mul (add x (point 1)) d) 2),divInt (mul w d) 2)

def GoodWeight (x w : I) : Prop :=
  0 < (weightDen x).lo ∧ weight x = w ∧ 0 < w.lo ∧ w.lo ≤ w.hi
instance (x w) : Decidable (GoodWeight x w) := by unfold GoodWeight; infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem checkedRule : abscissas.length = 19 ∧ ∀ x ∈ abscissas, GoodWeight x (weight x) := by
  have t : abscissas.all (fun x => decide (GoodWeight x (weight x))) = true := by decide +kernel
  exact ⟨by decide +kernel,fun x hx => of_decide_eq_true (List.all_eq_true.mp t x hx)⟩
#print axioms checkedRule
end Joint104.Literal.Fixed

-- Rule
namespace Joint104.Literal.Fixed
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
def rule : List (I × I) := [(⟨4323260534076984596716224291910712911644773182821615049466518310233,4323260534076984596716224291910712911644773182821615049466518310234⟩,⟨4285791539639631516802920553536108890002399091137407467227132673930,4285791539639631516802920553536108890002399091137407467227132674011⟩),
(⟨8534551251754004061201203292932096937803080326974521716352116929102,8534551251754004061201203292932096937803080326974521716352116929103⟩,⟨4118564346647267763073226980984577730276019745138247970559134973834,4118564346647267763073226980984577730276019745138247970559134974393⟩),
(⟨12524802410614540133501582100778345236503963998611842910193993938090,12524802410614540133501582100778345236503963998611842910193993938091⟩,⟨3844669084978669472846261548781296409941631291602231157360745772507,3844669084978669472846261548781296409941631291602231157360745776357⟩),
(⟨16190669384886652892689895868455677148208472309035334508874899894882,16190669384886652892689895868455677148208472309035334508874899894883⟩,⟨3471199963244816058192365103219127722516074144984874501404279996744,3471199963244816058192365103219127722516074144984874501404280019174⟩),
(⟨19437209689777254424644096362286703250037562059200696565135979800949,19437209689777254424644096362286703250037562059200696565135979800950⟩,⟨3007830813789023898157002245639125103030277499767009130605914924691,3007830813789023898157002245639125103030277499767009130605915015903⟩),
(⟨22180343262524527032923764677627633763465122979566723714776690717115,22180343262524527032923764677627633763465122979566723714776690717116⟩,⟨2466566103517710833507363257850404187479070309834488436370313348327,2466566103517710833507363257850404187479070309834488436370313681224⟩),
(⟨24349034993577734359075828962888736897345964076297808903714563475256,24349034993577734359075828962888736897345964076297808903714563475257⟩,⟨1861437189864610497737233629028991045645246976169317871312165471065,1861437189864610497737233629028991045645246976169317871312166308407⟩),
(⟨25887160570918285383776066853911023433530507941378682401946172271799,25887160570918285383776066853911023433530507941378682401946172271800⟩,⟨1208189163532855935834678211726176886120175636523841443069080513981,1208189163532855935834678211726176886120175636523841443069082083258⟩),
(⟨26755235582138328763271679170171707334887104324183012010811388217526,26755235582138328763271679170171707334887104324183012010811388217527⟩,⟨524688772720805884679551787797857211528902792697214278018960598680,524688772720805884679551787797857211528902792697214278018962093886⟩),
(⟨0,0⟩,⟨4342019378430495867672823536911930974194693869371880450351759598078,4342019378430495867672823536911930974194693869371880450351759598080⟩),
(⟨-4323260534076984596716224291910712911644773182821615049466518310234,-4323260534076984596716224291910712911644773182821615049466518310233⟩,⟨4285791539639631516802920553536108890002399091137407467227132673930,4285791539639631516802920553536108890002399091137407467227132674011⟩),
(⟨-8534551251754004061201203292932096937803080326974521716352116929103,-8534551251754004061201203292932096937803080326974521716352116929102⟩,⟨4118564346647267763073226980984577730276019745138247970559134973834,4118564346647267763073226980984577730276019745138247970559134974393⟩),
(⟨-12524802410614540133501582100778345236503963998611842910193993938091,-12524802410614540133501582100778345236503963998611842910193993938090⟩,⟨3844669084978669472846261548781296409941631291602231157360745772507,3844669084978669472846261548781296409941631291602231157360745776357⟩),
(⟨-16190669384886652892689895868455677148208472309035334508874899894883,-16190669384886652892689895868455677148208472309035334508874899894882⟩,⟨3471199963244816058192365103219127722516074144984874501404279996744,3471199963244816058192365103219127722516074144984874501404280019174⟩),
(⟨-19437209689777254424644096362286703250037562059200696565135979800950,-19437209689777254424644096362286703250037562059200696565135979800949⟩,⟨3007830813789023898157002245639125103030277499767009130605914924691,3007830813789023898157002245639125103030277499767009130605915015903⟩),
(⟨-22180343262524527032923764677627633763465122979566723714776690717116,-22180343262524527032923764677627633763465122979566723714776690717115⟩,⟨2466566103517710833507363257850404187479070309834488436370313348327,2466566103517710833507363257850404187479070309834488436370313681224⟩),
(⟨-24349034993577734359075828962888736897345964076297808903714563475257,-24349034993577734359075828962888736897345964076297808903714563475256⟩,⟨1861437189864610497737233629028991045645246976169317871312165471065,1861437189864610497737233629028991045645246976169317871312166308407⟩),
(⟨-25887160570918285383776066853911023433530507941378682401946172271800,-25887160570918285383776066853911023433530507941378682401946172271799⟩,⟨1208189163532855935834678211726176886120175636523841443069080513981,1208189163532855935834678211726176886120175636523841443069082083258⟩),
(⟨-26755235582138328763271679170171707334887104324183012010811388217527,-26755235582138328763271679170171707334887104324183012010811388217526⟩,⟨524688772720805884679551787797857211528902792697214278018960598680,524688772720805884679551787797857211528902792697214278018962093886⟩)]
theorem rule_exact : rule = abscissas.map (fun x => (x,weight x)) := by decide +kernel
#print axioms rule_exact
end Joint104.Literal.Fixed

-- Points
namespace Joint104.Literal.Fixed
def mapped (i : Nat) := rule.map (fun x => affineMap i x.1 x.2)

theorem mapped_exact (i : Nat) : mapped i = abscissas.map (fun x => affineMap i x (weight x)) := by
  rw [mapped,rule_exact,List.map_map]
  rfl
def meshPoints := (List.range 115).flatMap mapped

def Inside (i : Nat) (p : I × I) : Prop :=
  let (a,w) := cell i
  0 < a.lo ∧ a.lo = a.hi ∧ 0 < w.lo ∧ w.lo = w.hi ∧
  a.hi < p.1.lo ∧ p.1.lo ≤ p.1.hi ∧ p.1.hi < a.lo + w.lo ∧
  0 < p.2.lo ∧ p.2.lo ≤ p.2.hi
instance (i p) : Decidable (Inside i p) := by unfold Inside; infer_instance

def tiled (i : Nat) :=
  let (a,w) := cell i
  if i = 114 then (a.lo+w.lo == 38*S) else (a.lo+w.lo == (cell (i+1)).1.lo)

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def cellTest (i : Nat) := tiled i && (mapped i).length == 19 &&
    (mapped i).all (fun p => decide (Inside i p))
theorem chunk0 : [0, 1, 2, 3, 4].all cellTest = true := by decide +kernel
theorem chunk5 : [5, 6, 7, 8, 9].all cellTest = true := by decide +kernel
theorem chunk10 : [10, 11, 12, 13, 14].all cellTest = true := by decide +kernel
theorem chunk15 : [15, 16, 17, 18, 19].all cellTest = true := by decide +kernel
theorem chunk20 : [20, 21, 22, 23, 24].all cellTest = true := by decide +kernel
theorem chunk25 : [25, 26, 27, 28, 29].all cellTest = true := by decide +kernel
theorem chunk30 : [30, 31, 32, 33, 34].all cellTest = true := by decide +kernel
theorem chunk35 : [35, 36, 37, 38, 39].all cellTest = true := by decide +kernel
theorem chunk40 : [40, 41, 42, 43, 44].all cellTest = true := by decide +kernel
theorem chunk45 : [45, 46, 47, 48, 49].all cellTest = true := by decide +kernel
theorem chunk50 : [50, 51, 52, 53, 54].all cellTest = true := by decide +kernel
theorem chunk55 : [55, 56, 57, 58, 59].all cellTest = true := by decide +kernel
theorem chunk60 : [60, 61, 62, 63, 64].all cellTest = true := by decide +kernel
theorem chunk65 : [65, 66, 67, 68, 69].all cellTest = true := by decide +kernel
theorem chunk70 : [70, 71, 72, 73, 74].all cellTest = true := by decide +kernel
theorem chunk75 : [75, 76, 77, 78, 79].all cellTest = true := by decide +kernel
theorem chunk80 : [80, 81, 82, 83, 84].all cellTest = true := by decide +kernel
theorem chunk85 : [85, 86, 87, 88, 89].all cellTest = true := by decide +kernel
theorem chunk90 : [90, 91, 92, 93, 94].all cellTest = true := by decide +kernel
theorem chunk95 : [95, 96, 97, 98, 99].all cellTest = true := by decide +kernel
theorem chunk100 : [100, 101, 102, 103, 104].all cellTest = true := by decide +kernel
theorem chunk105 : [105, 106, 107, 108, 109].all cellTest = true := by decide +kernel
theorem chunk110 : [110, 111, 112, 113, 114].all cellTest = true := by decide +kernel
theorem cover : (List.range 115).all cellTest = true := by
  rw [show List.range 115 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30, 31, 32, 33, 34] ++ [35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44] ++ [45, 46, 47, 48, 49] ++ [50, 51, 52, 53, 54] ++ [55, 56, 57, 58, 59] ++ [60, 61, 62, 63, 64] ++ [65, 66, 67, 68, 69] ++ [70, 71, 72, 73, 74] ++ [75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84] ++ [85, 86, 87, 88, 89] ++ [90, 91, 92, 93, 94] ++ [95, 96, 97, 98, 99] ++ [100, 101, 102, 103, 104] ++ [105, 106, 107, 108, 109] ++ [110, 111, 112, 113, 114] by decide +kernel]
  simp only [List.all_append,chunk0,chunk5,chunk10,chunk15,chunk20,chunk25,chunk30,chunk35,chunk40,chunk45,chunk50,chunk55,chunk60,chunk65,chunk70,chunk75,chunk80,chunk85,chunk90,chunk95,chunk100,chunk105,chunk110,Bool.and_self]

theorem mesh_valid :
    meshPoints.length = 2185 ∧ (cell 0).1.lo = S/2^90 ∧
    ∀ i ∈ List.range 115, tiled i = true ∧ (mapped i).length = 19 ∧
      ∀ p ∈ mapped i, Inside i p := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simpa only [cellTest,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using cover
#print axioms mesh_valid
end Joint104.Literal.Fixed
