import Unified.Laplace30.G04CutoffB2R2

/-! B1--B5, source-only. V8 lattice-cutoff-comparison with every real
positive epsilon and every representing kappa. Deterministic symbol,
physical occupation and final sign wrapper only; L34 retains the
actual forward Evolution proof. Pending Lean replay. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Theory14.Dual (Model)
open SHEUnified.R3 (Start)
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Unified.Laplace30.DualOrder.Lattice

variable {D : Finset ℤ} {ξ γ α ε l : ℝ} {κ : Measure ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {X : Profile → ℝ → Ω → Profile}

/-- The true physical time/sample push-forward on independent laws. -/
def arbitraryOccupation_R2 (P : Measure Ω) (L : Model D) (T : ℝ≥0)
    (X₀ : ℝ → Ω → Profile) (f : Start D) (V : Family L) : Measure (Profile × Profile) :=
  ((volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod (P.prod (Q L))).map
    (fun z : ℝ × Ω × Space L =>
      (X₀ z.1 z.2.1,dualPath L f V ((T:ℝ)-z.1) z.2.2))

/-- B3: the exact occupation map is measurable; its finite measure
has mass T and is supported on the true two nonnegative states.
No moment bound beyond the actual Evolution package is added. -/
theorem arbitrary_occupation_law_R2 {L : Model D}
    (hX : Evolution P D L.l ξ γ L.α L.e T X)
    (f : Start D) (V W : Family L) (hV : Strong L V W)
    (x : Profile) (hx : x ∈ cone D) :
    let occ := arbitraryOccupation_R2 P L T (X x) f V
    Measurable (fun z : ℝ × Ω × Space L =>
      (X x z.1 z.2.1,dualPath L f V ((T:ℝ)-z.1) z.2.2)) ∧
    IsFiniteMeasure occ ∧ occ.real univ = T ∧
    (∀ᵐ p ∂occ, p.1 ∈ cone D ∧ p.2 ∈ cone D) := by
  intro occ
  let G : ℝ × Ω × Space L → Profile × Profile := fun z =>
    (X x z.1 z.2.1,dualPath L f V ((T:ℝ)-z.1) z.2.2)
  have mg : Measurable G :=
    (((hX.moment x hx).joint).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (((dual_moment hV f T).joint).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd.snd))
  have pc : MeasurableSet {p : Profile × Profile | p.1 ∈ cone D ∧ p.2 ∈ cone D} :=
    (cone_meas D).prod (cone_meas D)
  have pos : ∀ᵐ p ∂occ, p.1 ∈ cone D ∧ p.2 ∈ cone D := by
    change ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod (P.prod (Q L))).map G,
      p.1 ∈ cone D ∧ p.2 ∈ cone D
    refine (ae_map_iff mg.aemeasurable pc).mpr ?_
    refine (Measure.ae_prod_iff_ae_ae (mg pc)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((Measure.quasiMeasurePreserving_fst (ν:=Q L)).ae
      ((hX.law x hx).positive t ⟨ht.1.le,ht.2⟩)).and
      ((Measure.quasiMeasurePreserving_snd (μ:=P)).ae
        ((dual_law hV f T).positive ((T:ℝ)-t)
          ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩))
  refine ⟨mg,?_,?_,pos⟩
  · unfold occ arbitraryOccupation_R2
    infer_instance
  · change (((volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod (P.prod (Q L))).map G).real univ = T
    simp [Measure.real,Measure.map_apply mg MeasurableSet.univ,Measure.prod_apply,
      Measure.restrict_apply MeasurableSet.univ]

end Unified.Laplace30.DualOrder.Lattice
#print axioms Unified.Laplace30.DualOrder.Lattice.arbitraryOccupation_R2
#print axioms Unified.Laplace30.DualOrder.Lattice.arbitrary_occupation_law_R2
