import FarEndpoint
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

structure Label (P : Measure Ω) (F : Filtration ℝ≥0 m) (q H a K C c h : ℝ) where
  t : ℝ≥0
  x : ℝ
  tx : (5:ℝ)/4 ≤ t ∧ (t:ℝ) ≤ 3/2 ∧ |x| ≤ 1
  J : ℝ≥0 → Set ℝ
  rad : ∀ r ∈ Icc t 2, ∀ z ∈ J r, |z-x| < K * (h + r - t)^(1/q)
  w : Ω → ℝ
  wm : Measurable[F t] w
  wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ h^a
  I : Ω → ℝ
  im : Measurable I
  ib : ∀ᵐ z ∂P, I z = 0 ∨ I z = 1
  M : ℝ≥0 → Ω → ℝ
  mart : Martingale (fun u : Icc t (2:ℝ≥0) => M u.val) (interval F t 2) P
  mn : ∀ u ∈ Icc t 2, 0 ≤ᵐ[P] M u
  start : ∀ᵐ z ∂P, M t z ≤ C * h^a
  mass : ℝ≥0 → Ω → ℝ
  dom : ∀ u ∈ Icc t 2, mass u ≤ᵐ[P] M u
  success : ∀ u ∈ Icc t 2, ∀ᵐ z ∂P, I z = 1 → c * (h + u - t)^H ≤ mass u z
  X : ℝ≥0 → ℝ≥0 → Ω → ℝ
  xm : ∀ v ∈ Icc t 2, ∀ u ∈ Icc t v, Measurable[F u] (X v u)
  xn : ∀ v ∈ Icc t 2, ∀ᵐ z ∂P, ∀ u ∈ Icc t v, 0 ≤ X v u z
  loc : ∀ v ∈ Icc t 2, LocalOn P F t v (X v)
  endpoint : ∀ v ∈ Icc t 2, X v v =ᵐ[P] mass v
  bound : ∀ v ∈ Icc t 2, ∀ u ∈ Icc t v, X v u ≤ᵐ[P] mass u

abbrev pos (g : Ω → ℝ) := fun z => ENNReal.ofReal (g z)
variable (e f : Label P F q H a K C c h) {v : ℝ≥0}

theorem Label.time : e.t ≤ 2 := by
  change (e.t : ℝ) ≤ ((2:ℝ≥0):ℝ)
  norm_num
  linarith [e.tx.2.1]

theorem Label.last (hv : v ∈ Icc e.t 2) :
    condLExp (F v) P (pos (e.X 2 2)) ≤ᵐ[P] pos (e.X v v) := by
  have h2 : (2:ℝ≥0) ∈ Icc e.t 2 := ⟨e.time,le_rfl⟩
  have hl := condLocal hv.1 hv.2 (e.xm 2 h2 v hv) (e.loc 2 h2) (e.xn 2 h2)
  filter_upwards [hl,e.bound 2 h2 v hv,e.endpoint v hv] with z h1 h2' h3
  exact h1.trans (ENNReal.ofReal_le_ofReal (h2'.trans_eq h3.symm))

theorem Label.initial (hc : 0 ≤ C) (ht : e.t ≤ f.t) (hv : v ∈ Icc f.t 2) :
    ∀ᵐ z ∂P, ENNReal.ofReal (e.X v f.t z * f.X v f.t z) ≤
       ENNReal.ofReal C * ENNReal.ofReal (h^a) * condLExp (F f.t) P (pos (e.M 2)) z := by
  have he : v ∈ Icc e.t 2 := ⟨ht.trans hv.1,hv.2⟩
  have hd := condMart ht f.time e.mart e.mn
  filter_upwards [hd,e.xn v he, f.xn v hv, e.bound v he f.t ⟨ht,hv.1⟩,
    f.bound v hv f.t ⟨le_rfl,hv.1⟩, e.dom f.t ⟨ht,f.time⟩,
    f.dom f.t ⟨le_rfl,f.time⟩,f.start] with z hz ex fx eb fb ed fd fs
  unfold pos
  rw [← hz, ← ENNReal.ofReal_mul (show 0 ≤ C by exact hc)]
  have h1 := ex f.t ⟨ht,hv.1⟩
  have h2 := fx f.t ⟨le_rfl,hv.1⟩
  have h3 := fb.trans (fd.trans fs)
  rw [← ENNReal.ofReal_mul (h2.trans h3), mul_comm (e.X v f.t z)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul h3 (eb.trans ed) h1 (h2.trans h3))

theorem Label.lower (hv : v ∈ Icc e.t 2) {A : ℝ}
    (ha : A ≤ c * (h + v - e.t)^H) :
    ∀ᵐ z ∂P, ENNReal.ofReal A * pos e.I z ≤ pos (e.X v v) z := by
  filter_upwards [e.ib,e.endpoint v hv,e.success v hv] with z hi he hs
  unfold pos
  rw [he]
  rcases hi with hi|hi
  · simp [hi]
  · simpa only [hi, ENNReal.ofReal_one,mul_one] using
      ENNReal.ofReal_le_ofReal (ha.trans (hs hi))

#print axioms Label.last
#print axioms Label.initial
#print axioms Label.lower
end FarPair
