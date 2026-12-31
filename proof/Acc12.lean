import Stop12
import Unified.Theory09.Coefficient
open Filter MeasureTheory Set Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j : ℝ} {T : ℝ≥0} {D : PathData Ω}
set_option maxHeartbeats 140000

def field (u : Unified.Paths.Field Ω) (p : ℝ × Ω) (y : ℝ) : ℝ :=
  u p.1.toNNReal p.2 y

def en (u : Unified.Paths.Field Ω) (j : ℝ) (o : Ω) (p : ℝ × ℝ) :=
  (field u (p.1,o) p.2)^j

theorem acc_exact (hj : 0 ≤ j) (o : Ω) (s : ℝ≥0)
    (hi : Integrable (en u j o) (Unified.Clock.spaceTime s)) :
    ENNReal.ofReal (∫ t in Ioc 0 (s:ℝ), powerRate (field u) j t o) = acc u j o s := by
  have hf : (∫ p, en u j o p ∂Unified.Clock.spaceTime s) =
      ∫ t in Ioc 0 (s:ℝ), powerRate (field u) j t o := integral_prod (en u j o) hi
  rw [← hf,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun p => Real.rpow_nonneg (u p.1.toNNReal o p.2).2 _))]
  apply lintegral_congr
  intro p
  simp only [en,field,Unified.Clock.power]
  exact (ENNReal.ofReal_rpow_of_nonneg (u p.1.toNNReal o p.2).2 hj).symm.trans
    (congrArg (fun x : ℝ≥0∞ => x ^ j) ENNReal.ofReal_coe_nnreal)


theorem from_acc (hj : 0 ≤ j) (o : Ω) (s : ℝ≥0)
    (hi : Integrable (en u j o) (Unified.Clock.spaceTime s)) (x : ℝ)
    (hx : 0 ≤ x) (he : ENNReal.ofReal x = acc u j o s) :
    x = ∫ t in Ioc 0 (s:ℝ), powerRate (field u) j t o := by
  rw [← acc_exact hj o s hi] at he
  apply (ENNReal.ofReal_eq_ofReal_iff hx _).mp he
  apply integral_nonneg
  intro t
  unfold powerRate
  apply integral_nonneg
  intro y
  exact Real.rpow_nonneg (u t.toNNReal o y).2 _
theorem original_energy (o : Ω) (h : Origin D X u a j T o) (hj : 0 ≤ j)
    (hi : ∀ s ≤ T, Integrable (en u j o) (Unified.Clock.spaceTime s))
    (hs : ∀ s ≤ T, Integrable (en u 2 o) (Unified.Clock.spaceTime s))
    (pj : ∀ t ∈ Icc 0 D.T, 0 ≤ D.Aj o t)
    (ps : ∀ t ∈ Icc 0 D.T, 0 ≤ D.A₂ o t) :
    EnergyLaw D (field u) j o := by
  have sq : squareRate (field u) = powerRate (field u) 2 := by
    funext t w
    simp [squareRate,powerRate]
  have eq (t : ℝ) (ht : t ∈ Icc 0 D.T) : (⟨t,ht.1⟩ : ℝ≥0) ≤ T := by
    exact show t ≤ (T:ℝ) from ht.2.trans_eq h.horizon
  constructor
  · rw [h.horizon]
    exact (hi T le_rfl).integral_prod_left
  · rw [sq,h.horizon]
    exact (hs T le_rfl).integral_prod_left
  · exact Eventually.of_forall (fun t y => (u t.toNNReal o y).2)
  · intro t ht
    exact from_acc hj o _ (hi _ (eq t ht)) _ (pj t ht) (h.aj _ (eq t ht))
  · intro t ht
    rw [sq]
    exact from_acc (by norm_num : (0:ℝ) ≤ 2) o _ (hs _ (eq t ht)) _ (ps t ht) (h.sq _ (eq t ht))

