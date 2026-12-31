import ExpProjection

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

def killedRate (p : ℝ → Ω → ℝ) (τ : Ω → ℝ) (t : ℝ) (ω : Ω) :=
  if t ≤ τ ω then p t ω else 0

def expRead (Z : ℝ≥0 → Ω → ℝ) (q : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :=
  Real.exp (∫ s in Ioc 0 t, q s ω) * Z t.toNNReal ω

/-- A local exponential martingale with a signed time density p.
No expectation increment of the tested process Y is assumed. -/
structure LocalExp (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (p Y : ℝ → Ω → ℝ) (T : ℝ) where
  τ : ℕ → Ω → ℝ
  Z : ℕ → ℝ≥0 → Ω → ℝ
  measurable : ∀ n, Measurable (τ n)
  cover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, T ≤ τ n ω
  mart : ∀ n, Martingale (Z n) F P
  nn : ∀ n, ∀ᵐ ω ∂P, ∀ s, 0 ≤ Z n s ω
  ac : ∀ᵐ ω ∂P, IntegrableOn (fun u => p u ω) (Ioc 0 T)
  adapt : ∀ n, ∀ s ∈ Ioc 0 T, Measurable[F s.toNNReal] (weightedRate (killedRate p (τ n)) s)
  joint : ∀ n, Measurable (Function.uncurry (weightedRate (killedRate p (τ n))))
  obs : ∀ n, ∀ s ∈ Icc 0 T, Measurable (expRead (Z n) (killedRate p (τ n)) s)
  bound : ∀ n, ∀ s ∈ Icc 0 T, ∀ᵐ ω ∂P, ‖expRead (Z n) (killedRate p (τ n)) s ω‖ ≤ 1
  read : ∀ n, ∀ s ∈ Icc 0 T, ∀ᵐ ω ∂P, s ≤ τ n ω →
    expRead (Z n) (killedRate p (τ n)) s ω = Y s ω

variable {Y : ℝ → Ω → ℝ}

def LocalExp.mask (r : LocalExp P F p Y T) (n : ℕ) (z : ℝ × Ω) :=
  if z.1 ≤ r.τ n z.2 then Y z.1 z.2 * p z.1 z.2 else 0

theorem LocalExp.mask_int (r : LocalExp P F p Y T)
    (hi : Integrable (fun z : ℝ × Ω => Y z.1 z.2 * p z.1 z.2) ((slab 0 T).prod P))
    (n : ℕ) :
    Integrable (r.mask n) ((slab 0 T).prod P) := by
  let A := {z : ℝ × Ω | z.1 ≤ r.τ n z.2}
  have ha : MeasurableSet A := measurableSet_le measurable_fst ((r.measurable _).comp measurable_snd)
  exact hi.indicator ha

theorem LocalExp.mask_eq (r : LocalExp P F p Y T) (n : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 T) :
    ∀ᵐ ω ∂P, r.mask n (s,ω) = expRead (r.Z n) (killedRate p (r.τ n)) s ω *
      killedRate p (r.τ n) s ω := by
  filter_upwards [r.read n s ⟨hs.1.le,hs.2⟩] with ω he
  by_cases h : s ≤ r.τ n ω
  · rw [he h]
    simp [mask,killedRate,h]
  · simp [mask,killedRate,h]

theorem LocalExp.stop_identity (r : LocalExp P F p Y T)
    (hi : Integrable (fun z : ℝ × Ω => Y z.1 z.2 * p z.1 z.2) ((slab 0 T).prod P))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ z, r.mask n z ∂(slab 0 t).prod P) =
      (∫ ω, expRead (r.Z n) (killedRate p (r.τ n)) t ω ∂P) -
        ∫ ω, expRead (r.Z n) (killedRate p (r.τ n)) 0 ω ∂P := by
  let B := killedRate p (r.τ n)
  have hm := (r.mask_int hi n).mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) (le_refl volume)) (le_refl P))
  have hA : Integrable (r.mask n) ((slab 0 t).prod P) := hm
  have aux := stopped_aux_int (r.mart n) (r.nn n) (p := B) (T := t)
    (A := r.mask n) (fun s hs => (r.mask_eq n s (Ioc_subset_Ioc_right ht.2 hs)).mono
      fun ω hw => by rw [hw]; unfold expRead weightedRate; ring)
    (fun s hs => r.adapt n s (Ioc_subset_Ioc_right ht.2 hs)) (r.joint n) hA
  have hac : ∀ᵐ ω ∂P, IntegrableOn (fun u => B u ω) (Ioc 0 t) := by
    filter_upwards [r.ac] with ω hw
    exact ((hw.mono_set (Ioc_subset_Ioc_right ht.2)).indicator
      (measurableSet_Iic (a := r.τ n ω)))
  have he := untilt_mart ht.1 (r.mart n) (Y := expRead (r.Z n) B)
    (fun _ _ => ae_of_all _ fun _ => rfl) hac
    (fun s hs => r.adapt n s (Ioc_subset_Ioc_right ht.2 hs)) aux
  rw [integral_prod _ hA]
  refine Eq.trans (integral_congr_ae ?_) he.2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact integral_congr_ae (r.mask_eq n s (Ioc_subset_Ioc_right ht.2 hs))

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.LocalExp.mask_eq
#print axioms Unified.Theory13.DC30.LocalExp.mask_eq
#check Unified.Theory13.DC30.LocalExp.stop_identity
#print axioms Unified.Theory13.DC30.LocalExp.stop_identity
