import DisjointProducts06

open MeasureTheory Set Filter Group06.Disjoint
open scoped NNReal ENNReal
noncomputable section
namespace FarPair

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s v : ℝ≥0}

theorem pull {G : MeasurableSpace Ω} (hG : G ≤ m)
    {Z W : Ω → ℝ≥0∞} (hz : Measurable[m] Z) (hw : Measurable[G] W) :
    (∫⁻ x, W x * Z x ∂P) = ∫⁻ x, W x * condLExp G P Z x ∂P := by
  letI : MeasurableSpace Ω := m
  have hc : Measurable (condLExp G P Z) :=
    (measurable_condLExp G P Z).mono hG le_rfl
  refine @Measurable.ennreal_induction Ω G
    (fun w => (∫⁻ x, w x * Z x ∂P) = ∫⁻ x, w x * condLExp G P Z x ∂P) ?_ ?_ ?_ W hw
  · intro c A ha
    have eq (f : Ω → ℝ≥0∞) :
        (fun x => A.indicator (fun _ => c) x * f x) =
          A.indicator (fun x => c * f x) := by
      funext x
      by_cases h : x ∈ A <;> simp [h]
    rw [eq Z, eq (condLExp G P Z), lintegral_indicator (hG A ha),
      lintegral_indicator (hG A ha), lintegral_const_mul c hz,
      lintegral_const_mul c hc, setLIntegral_condLExp hG P Z ha]
  · intro f g _ hf _ ih jh
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (f := fun x => f x * Z x) ((hf.mono hG le_rfl).mul hz),
      lintegral_add_left (f := fun x => f x * condLExp G P Z x) ((hf.mono hG le_rfl).mul hc), ih, jh]
  · intro f hf hmono ih
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun n x => f n x * Z x)
      (fun n => ((hf n).mono hG le_rfl).mul hz)
      (fun _ _ h x => mul_le_mul_left (hmono h x) _),
      lintegral_iSup (f := fun n x => f n x * condLExp G P Z x)
      (fun n => ((hf n).mono hG le_rfl).mul hc)
      (fun _ _ h x => mul_le_mul_left (hmono h x) _)]
    exact iSup_congr ih

theorem test {G : MeasurableSpace Ω} (hG : G ≤ m)
    {Z W U : Ω → ℝ≥0∞} (hz : Measurable[m] Z) (hw : Measurable[G] W)
    (h : condLExp G P Z ≤ᵐ[P] U) :
    (∫⁻ x, W x * Z x ∂P) ≤ ∫⁻ x, W x * U x ∂P := by
  letI : MeasurableSpace Ω := m
  rw [pull hG hz hw]
  exact lintegral_mono_ae (h.mono fun x hx => mul_le_mul_right hx _)

-- s = later label time. X,Y are the two pairings to v.
-- Z is the terminal killed mass of f, D the terminal free mass of e.
-- A = c δ^H R^ω, B = c (1/2)^H. No moment assumption on X*Y.
theorem weighted {X Y : ℝ≥0 → Ω → ℝ}
    {be bf wf ie jf Z D : Ω → ℝ≥0∞} {A B C scale : ℝ≥0∞}
    (hsv : s ≤ v) (hp : ProductResult P F s v X Y)
    (hx : Measurable[F v] (X v)) (hy : Measurable[F v] (Y v))
    (he : Measurable[F s] be) (hf : Measurable[F s] bf)
    (hw : Measurable[F s] wf) (hscale : ∀ x, bf x * scale = wf x)
    (hz : Measurable[m] Z) (hd : Measurable D)
    (hn : ∀ᵐ x ∂P, 0 ≤ X v x)
    (hl : ∀ᵐ x ∂P, A * ie x ≤ ENNReal.ofReal (X v x))
    (hr : ∀ᵐ x ∂P, B * jf x ≤ Z x)
    (ht : condLExp (F v) P Z ≤ᵐ[P] fun x => ENNReal.ofReal (Y v x))
    (hs : ∀ᵐ x ∂P, ENNReal.ofReal (X s x * Y s x) ≤
      C * scale * condLExp (F s) P D x) :
    (∫⁻ x, be x * bf x * (A * ie x * (B * jf x)) ∂P) ≤
      ∫⁻ x, C * (be x * wf x) * D x ∂P := by
  have hab := he.mul hf
  calc
    _ ≤ ∫⁻ x, be x * bf x * ENNReal.ofReal (X v x) * Z x ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hl, hr] with x l r
      rw [mul_assoc (be x * bf x) (ENNReal.ofReal (X v x))]
      gcongr
    _ ≤ ∫⁻ x, be x * bf x * ENNReal.ofReal (X v x) * ENNReal.ofReal (Y v x) ∂P :=
      test (F.le v) hz ((hab.mono (F.mono hsv) le_rfl).mul hx.ennreal_ofReal) ht
    _ = ∫⁻ x, be x * bf x * ENNReal.ofReal (X v x * Y v x) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hn] with x h
      rw [mul_assoc (be x * bf x), ENNReal.ofReal_mul h]
    _ ≤ ∫⁻ x, be x * bf x * ENNReal.ofReal (X s x * Y s x) ∂P :=
      test (F.le s) (((hx.mul hy).mono (F.le v) le_rfl).ennreal_ofReal) hab hp.2.2
    _ ≤ ∫⁻ x, C * (be x * wf x) * condLExp (F s) P D x ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hs] with x h
      refine (mul_le_mul_right h (be x * bf x)).trans_eq ?_
      rw [← hscale x]
      ac_rfl
    _ = _ := (pull (F.le s) hd ((measurable_const (a := C)).mul (he.mul hw))).symm

theorem spatial {x y r u : ℝ} (h : r + u ≤ |x-y|) :
    Disjoint {z : ℝ | |z-x| < r} {z : ℝ | |z-y| < u} := by
  rw [Set.disjoint_left]
  intro z hz hz'
  change |z-x| < r at hz
  change |z-y| < u at hz'
  rw [abs_sub_comm z x] at hz
  exact (not_lt_of_ge h) ((abs_sub_le x z y).trans_lt (add_lt_add hz hz'))

theorem split_scale {q R δ gap x y : ℝ} (hq : 2 ≤ q)
    (hR : 0 < R) (h1 : R ≤ 1) (hd : δ ≤ 1)
    (hdist : R ≤ max |x-y| (Real.sqrt gap)) :
    δ * R^q ≤ gap ∨ R ≤ |x-y| ∧ gap < δ * R^q := by
  by_cases h : δ * R^q ≤ gap
  · exact Or.inl h
  refine Or.inr ⟨?_, lt_of_not_ge h⟩
  rcases le_max_iff.mp hdist with a | a
  · exact a
  have b := Real.rpow_le_rpow_of_exponent_ge hR h1 hq
  rw [Real.rpow_two] at b
  have g : 0 ≤ gap := by
    by_contra! hg
    rw [Real.sqrt_eq_zero_of_nonpos hg.le] at a
    exact (not_lt_of_ge a) hR
  exact (h ((mul_le_of_le_one_left (Real.rpow_nonneg hR.le q) hd).trans
    (b.trans (by nlinarith [Real.sq_sqrt g])))).elim

#print axioms pull
#print axioms test
#print axioms weighted
#print axioms spatial
#print axioms split_scale
end FarPair
