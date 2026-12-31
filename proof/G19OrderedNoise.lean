import G19OrderedOutput

open Filter Set MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Stable
open Unified.Local17.Physical
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {α γ : ℝ}
    {U Z : Paths.Process Ω} {u z : Paths.Field Ω}

abbrev Scalar (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ

def UnitWeights (F : Filtration ℝ≥0 m) (α : ℝ) (r s : Scalar Ω) : Prop :=
  PredictableField F r ∧ PredictableField F s ∧
  ∀ t w x, 0 ≤ r t w x ∧ 0 ≤ s t w x ∧ (r t w x)^α + (s t w x)^α = 1

theorem concrete_weights (ha : 0 < α) (hg : 1/α ≤ γ)
    (pu : Paths.PredictableField F.predictable u) (pz : Paths.PredictableField F.predictable z) :
    UnitWeights F α (leftWeight α γ u z) (rightWeight α γ u z) := by
  obtain ⟨l,r⟩ := weights_pred pu pz α γ
  refine ⟨l,r,?_⟩
  intro t w x
  obtain ⟨a,b,c,_⟩ := normalized ha hg (u t w x) (z t w x)
  exact ⟨a,b,c⟩

theorem split_enorm {x y z : ℝ} (h : x ^ 2 = y ^ 2 + z ^ 2) :
    ‖x ^ 2‖ₑ = ‖y ^ 2‖ₑ + ‖z ^ 2‖ₑ := by
  rw [Real.eNorm_eq_ofReal (sq_nonneg x),Real.eNorm_eq_ofReal (sq_nonneg y),
    Real.eNorm_eq_ofReal (sq_nonneg z),h,ENNReal.ofReal_add (sq_nonneg y) (sq_nonneg z)]

theorem split_plane {f g h : ℝ × ℝ → ℝ≥0∞} (mg : Measurable g)
    (e : ∀ p, f p = g p + h p) (T : ℝ≥0) :
    (∫⁻ t in Ioc (0:ℝ) T, ∫⁻ x, f (t,x)) =
    (∫⁻ t in Ioc (0:ℝ) T, ∫⁻ x, g (t,x)) +
    (∫⁻ t in Ioc (0:ℝ) T, ∫⁻ x, h (t,x)) := by
  have m : Measurable (fun t : ℝ => ∫⁻ x, g (t,x)) := mg.lintegral_prod_right'
  rw [← lintegral_add_left m]
  apply lintegral_congr
  intro t
  have n : Measurable (fun x : ℝ => g (t,x)) := mg.comp measurable_prodMk_left
  rw [← lintegral_add_left n]
  exact lintegral_congr (fun x => e (t,x))

def sqfield (I : Scalar Ω) (w : Ω) (p : ℝ × ℝ) : ℝ≥0∞ := ‖I p.1.toNNReal w p.2 ^ 2‖ₑ

theorem sqfield_meas {I : Scalar Ω} (pi : PredictableField F I) (w : Ω) :
    Measurable (sqfield I w) := by
  have mi : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => I p.1.1 p.1.2 p.2) :=
    Measurable.mono pi (MeasurableSpace.prod_mono (gap_pred_le F) le_rfl) le_rfl
  have mp : Measurable (fun p : ℝ × ℝ => ((p.1.toNNReal,w),p.2)) :=
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  exact ((mi.comp mp).pow_const (2:ℕ)).eNorm

theorem energy_split {H I K : Scalar Ω} (pi : PredictableField F I)
    (e : ∀ s w x, H s w x ^ 2 = I s w x ^ 2 + K s w x ^ 2)
    (T : ℝ≥0) (w : Ω) :
    pathEnergy H T w = pathEnergy I T w + pathEnergy K T w :=
  split_plane (f:=sqfield H w) (h:=sqfield K w) (sqfield_meas pi w)
    (fun p => split_enorm (e p.1.toNNReal w p.2)) T

theorem rotated_clock {H I K r s : Scalar Ω} (un : UnitWeights F 2 r s)
    (ei : ∀ t w x, H t w x * r t w x = I t w x)
    (ek : ∀ t w x, H t w x * s t w x = K t w x)
    (pi : PredictableField F I) (li : LocallySquareIntegrable P I)
    (lk : LocallySquareIntegrable P K) : LocallySquareIntegrable P H := by
  have e (t w x) : H t w x ^ 2 = I t w x ^ 2 + K t w x ^ 2 := by
    have h := (un.2.2 t w x).2.2
    rw [Real.rpow_two,Real.rpow_two] at h
    rw [← ei,← ek,mul_pow,mul_pow,← mul_add,h,mul_one]
  intro T
  filter_upwards [li T,lk T] with w a b
  rw [energy_split pi e,ENNReal.add_ne_top]
  exact ⟨a,b⟩

/-- The unresolved white-noise change of integrator has no reference to
the heat equation, its starts, test functions or solution densities. -/
def WhiteRotation (W B A : WhiteNoise P F) (r s : Scalar Ω) : Prop :=
  ∀ H I K : Scalar Ω, (∀ t w x, H t w x * r t w x = I t w x) →
    (∀ t w x, H t w x * s t w x = K t w x) →
    ∀ (ph : PredictableField F H) (pi : PredictableField F I) (pk : PredictableField F K)
      (lh : LocallySquareIntegrable P H) (li : LocallySquareIntegrable P I)
      (lk : LocallySquareIntegrable P K), ∀ᵐ w ∂P, ∀ t,
      localIntegral A ph lh t w = localIntegral W pi li t w + localIntegral B pk lk t w

theorem white_substitution {W B A : WhiteNoise P F}
    (hg : 1/(2:ℝ) ≤ γ) (pu : Paths.PredictableField F.predictable u)
    (pz : Paths.PredictableField F.predictable z)
    (rot : WhiteRotation W B A (leftWeight 2 γ u z) (rightWeight 2 γ u z)) :
    WhiteSubstitution W B A γ u z := by
  intro f hf
  dsimp only
  intro ph pi pk li lk
  have un := concrete_weights (by norm_num : (0:ℝ)<2) hg pu pz
  have ei := fun t w x => (weighted_white hg (fun p => f p.2) u z t w x).1
  have ek := fun t w x => (weighted_white hg (fun p => f p.2) u z t w x).2
  have lh := rotated_clock un ei ek pi li lk
  exact ⟨lh,rot _ _ _ ei ek ph pi pk lh li lk⟩

/-- Zero scaled marks are discarded. The identity is required only on
predictable tests vanishing at zero, with genuine compensated inputs. -/
def MarkedRescaling (D B A : MarkedPRM a P F) (r s : Scalar Ω) : Prop :=
  ∀ g : Ω × Point → ℝ, MarkedPredictable F g →
    (∀ w t y, g (w,t,y,0) = 0) →
    ∀ I K : ℝ≥0 → Ω → ℝ,
      Compensated D (fun p => g (p.1,scaleMark r p.1 p.2)) I →
      Compensated B (fun p => g (p.1,scaleMark s p.1 p.2)) K →
      Compensated A g (I+K)

theorem marked_substitution {D B A : MarkedPRM a P F}
    (hg : 1/a.val ≤ γ) (pu : Paths.PredictableField F.predictable u)
    (pz : Paths.PredictableField F.predictable z)
    (rot : MarkedRescaling D B A (leftWeight a.val γ u z) (rightWeight a.val γ u z)) :
    MarkedSubstitution D B A γ u z := by
  intro f hf I K fi fk
  have ps : Paths.PredictableField F.predictable (u+z) := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have x : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := pu
    have y : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => z p.1.1 p.1.2 p.2) := pz
    exact x.add y
  let g : Ω × Point → ℝ := fun p => markField γ (u+z) f p.1 p.2
  have pg : MarkedPredictable F g := markField_predictable ps γ hf.1.continuous.measurable
  have h0 : ∀ w t y, g (w,t,y,0) = 0 := by
    intro w t y
    simp [g,markField]
  have e := weighted_marked (zero_lt_one.trans a.property.1) hg f u z
  refine rot g pg h0 I K ?_ ?_
  · have h : (fun p : Ω × Point => g (p.1,scaleMark (leftWeight a.val γ u z) p.1 p.2)) =
        (fun p => markField γ u f p.1 p.2) :=
      funext fun p => (e p.1 p.2).1
    rw [h]
    exact fi
  have h : (fun p : Ω × Point => g (p.1,scaleMark (rightWeight a.val γ u z) p.1 p.2)) =
      (fun p => markField 1 (source a.val γ u z) f p.1 p.2) :=
    funext fun p => (e p.1 p.2).2
  rw [h]
  exact fk

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.UnitWeights
#print axioms SHEUnified.Group19.Triangle.UnitWeights
#check @SHEUnified.Group19.Triangle.concrete_weights
#print axioms SHEUnified.Group19.Triangle.concrete_weights
#check @SHEUnified.Group19.Triangle.energy_split
#print axioms SHEUnified.Group19.Triangle.energy_split
#check @SHEUnified.Group19.Triangle.rotated_clock
#print axioms SHEUnified.Group19.Triangle.rotated_clock
#check @SHEUnified.Group19.Triangle.WhiteRotation
#print axioms SHEUnified.Group19.Triangle.WhiteRotation
#check @SHEUnified.Group19.Triangle.white_substitution
#print axioms SHEUnified.Group19.Triangle.white_substitution
#check @SHEUnified.Group19.Triangle.MarkedRescaling
#print axioms SHEUnified.Group19.Triangle.MarkedRescaling
#check @SHEUnified.Group19.Triangle.marked_substitution
#print axioms SHEUnified.Group19.Triangle.marked_substitution
