import G19Halves
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

open Classical
variable {ι : Type*} [Fintype ι] {M : Ω → Measure Point}

variable {V : ι → Window a} {C : Window a} {T : Set (Counts ι)} {S : Set Ω}
    {t : ℝ≥0} {Y Z : Ω → Counts ι} {ε : ℝ}
variable [F.IsComplete P]

theorem before_meas (p : Paid P F a M) (V : ι → Window a) (c : ℝ≥0) :
    Measurable[F c] (tally M (earlier c ∘ V)) :=
  by
  apply @Measurable.of_eval Ω ι (fun _ => ℝ) (F c) _
  intro i
  exact
    (p.past _ (earlier c (V i)).measurable c (fun _ h => h.2)).ennreal_toReal

theorem CloseLaw.iterate (h : CloseLaw P S Y Z ε) (pair : markedPair D B)
    (un : UnitWeights F a.val r s) (g : Guards r s C V)
    (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1) (hS : MeasurableSet[F t] S)
    (hY : Measurable[F t] Y) (hZ : Measurable[F t] Z) (n : ℕ) :
    CloseLaw P S (Y + tally (scaledSum D B r s) V) (Z + tally D.N V)
      (ε + 32*((intensity a).real C.carrier)^2 * (1/2)^n) := by
  induction n generalizing Y Z C V ε t with
  | zero => simpa using h.grow_step pair un g ht hS hY hZ
  | succ n ih =>
    obtain ⟨c,hc,hc'⟩ := half_window C
    have l : Guards r s (earlier c C) (earlier c ∘ V) := g.cut measurableSet_Iic
    have r' : Guards r s (later c C) (later c ∘ V) := g.cut measurableSet_Ioi
    have left := ih h l (fun i q hq => ht i q hq.1) hS hY hZ
    have hy : Measurable[F (max t c)] (Y + tally (scaledSum D B r s) (earlier c ∘ V)) :=
      (hY.mono (F.mono (le_max_left _ _)) le_rfl).add
        ((before_meas (sum_paid D B un) V c).mono (F.mono (le_max_right _ _)) le_rfl)
    have hz : Measurable[F (max t c)] (Z + tally D.N (earlier c ∘ V)) :=
      (hZ.mono (F.mono (le_max_left _ _)) le_rfl).add
        ((before_meas (input_paid D) V c).mono (F.mono (le_max_right _ _)) le_rfl)
    have right := ih left r' (t:=max t c) (fun i q hq => max_lt (ht i q hq.1) hq.2)
      (F.mono (le_max_left _ _) _ hS) hy hz
    rw [hc,hc',show ε + 32 * ((intensity a).real C.carrier / 2)^2 * (1/2)^n +
      32 * ((intensity a).real C.carrier / 2)^2 * (1/2)^n =
      ε + 32*((intensity a).real C.carrier)^2 * (1/2)^(n+1) by ring,
      add_assoc Y,add_assoc Z] at right
    exact right.change (EventuallyEq.rfl.add (cut_tally (sum_paid D B un) V c))
      (EventuallyEq.rfl.add (cut_tally (input_paid D) V c))

theorem guarded_law (pair : markedPair D B) (un : UnitWeights F a.val r s)
    (g : Guards r s C V) (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1)
    (hS : MeasurableSet[F t] S) (hT : MeasurableSet T) :
    hitLaw P S (tally (scaledSum D B r s) V) T = hitLaw P S (tally D.N V) T := by
  have h : CloseLaw P S (0 : Ω → Counts ι) 0 0 := by intro _ _; simp
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (32*((intensity a).real C.carrier)^2)
  rw [mul_zero] at lim
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto lim
  filter_upwards with n
  simpa only [zero_add] using h.iterate pair un g ht hS measurable_const measurable_const n T hT

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.before_meas
#print axioms SHEUnified.Group19.Triangle.before_meas
#check @SHEUnified.Group19.Triangle.CloseLaw.iterate
#print axioms SHEUnified.Group19.Triangle.CloseLaw.iterate
#check @SHEUnified.Group19.Triangle.guarded_law
#print axioms SHEUnified.Group19.Triangle.guarded_law

