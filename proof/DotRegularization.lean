import DotSlab

/-! Conditional on a realized raw subsequential limit and its driver,
append every requested finite list of integrals. The functions in the
conclusion are the locally defined integrals of the original amplitudes.
For exhausting intervals, the amplitude at the limit is the power law. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}

variable [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] [F₀.IsComplete P] [F₀.IsRightContinuous]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {U : ∀ n, Fin m → Paths.Field (Ωn n)} {V : Fin m → Paths.Field Ω}
    {ι : Type} [Fintype ι] {g : ι → QT (T+1) → ℝ} {γ : ℝ}

def config {a γ : ℝ} (ha : RootAux.Admissible a γ) : Parameters := ⟨a,γ,ha⟩

theorem readAt (r : Parameters) (T : ℕ) (k : Fin m)
    {f : QT (T+1) → ℝ} (hf : Measurable f) (hb : Bornology.IsBounded (range f)) :
    Read r.a (T+1) (times f (fun x => ⇑(project r T k x))) :=
  by
    letI : Fact (1 ≤ ENNReal.ofReal r.a) := ⟨ENNReal.one_le_ofReal.mpr r.ok.lower.le⟩
    exact read_times r.ok.lower.le (project_cont r T k) hf hb

scoped instance obsMetric (m : ℕ) : MetrizableSpace (Observed slabs m) := by
  have : MetrizableSpace (E slabs) :=
    MetrizableSpace.subtype {u : ∀ T, Lp ℝ 1 (slabs T) × Lp ℝ 2 (slabs T) |
      ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ ∀ T, ⇑(u T).1 =ᵐ[slabs T] f ∧ ⇑(u T).2 =ᵐ[slabs T] f}
  have : MetrizableSpace (Fin m → E slabs) := metrizableSpace_pi
  exact metrizableSpace_prod

scoped instance extMetric (q : Parameters) (m : ℕ) : MetrizableSpace (Extended slabs m q.p) := by
  have : MetrizableSpace (G23.Fields.F slabs q.p) :=
    MetrizableSpace.subtype {u : ∀ T, Lp ℝ q.p (slabs T) |
      ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ ∀ T, ⇑(u T) =ᵐ[slabs T] f}
  have : MetrizableSpace (Fin m → G23.Fields.F slabs q.p) := metrizableSpace_pi
  exact metrizableSpace_prod

theorem regularization_white (ok : RootAux.Admissible 2 γ)
    {s : ℕ → Scheme 2} {b : Scheme 2} (reg : (config ok).Regime s b)
    (Bn : ∀ n, WhiteNoise (Pn n) (Fn n)) (B : WhiteNoise P F₀)
    (law : TendstoInDistribution X atTop L Pn P)
    (rn : ∀ n, (fun ω => (X n ω).2) =ᵐ[Pn n] packWhite ∘ whiteSheet (Bn n))
    (rl : (fun ω => (L ω).2) =ᵐ[P] packWhite ∘ whiteSheet B)
    (hn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (hl : Realized P F₀ L V)
    (k : ι → Fin m) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i))) :
    let q := config ok
    TendstoInDistribution (fun n ω => (q.append (s n) (X n ω),fun i =>
      white (Bn n) (((hn n).source q (s n) T (k i)).multiply (hg i) (hb i))
        (readAt q T (k i) (hg i) (hb i))
        (times_supported (g i) (coeffField q (s n) (U n (k i)))) ω)) atTop
      (fun ω => (q.append b (L ω),fun i =>
      white B ((hl.source q b T (k i)).multiply (hg i) (hb i))
        (readAt q T (k i) (hg i) (hb i))
        (times_supported (g i) (coeffField q b (V (k i)))) ω)) Pn P := by
  let q := config ok
  exact common_white (D:=packed (m:=m) q) (N:=T+1) (g:=g)
    (f:=fun i => project q T (k i))
    (U:=fun n i => coeffField q (s n) (U n (k i))) (V:=fun i => coeffField q b (V (k i)))
    Bn B (extended_law reg law) (packed_cont q) rn rl
    (fun i => project_cont q T (k i)) hg hb
    (fun n i => (hn n).source q (s n) T (k i)) (fun i => hl.source q b T (k i))

theorem regularization_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {s : ℕ → Scheme α.val} {b : Scheme α.val} (reg : (config ok).Regime s b)
    (Bn : ∀ n, Stable.MarkedPRM α (Pn n) (Fn n)) (B : Stable.MarkedPRM α P F₀)
    (law : TendstoInDistribution X atTop L Pn P)
    (rn : ∀ n, (fun ω => (X n ω).2) =ᵐ[Pn n] pack ∘ fullArray (Bn n) .all)
    (rl : (fun ω => (L ω).2) =ᵐ[P] pack ∘ fullArray B .all)
    (hn : ∀ n, Realized (Pn n) (Fn n) (X n) (U n)) (hl : Realized P F₀ L V)
    (k : ι → Fin m) (hg : ∀ i, Measurable (g i))
    (hb : ∀ i, Bornology.IsBounded (range (g i))) :
    let q := config ok
    TendstoInDistribution (fun n ω => (q.append (s n) (X n ω),fun i =>
      jump (Bn n) (((hn n).source q (s n) T (k i)).multiply (hg i) (hb i))
        (readAt q T (k i) (hg i) (hb i))
        (times_supported (g i) (coeffField q (s n) (U n (k i)))) ω)) atTop
      (fun ω => (q.append b (L ω),fun i =>
      jump B ((hl.source q b T (k i)).multiply (hg i) (hb i))
        (readAt q T (k i) (hg i) (hb i))
        (times_supported (g i) (coeffField q b (V (k i)))) ω)) Pn P := by
  let q := config ok
  exact common_jump (D:=packed (m:=m) q) (N:=T+1) (g:=g)
    (f:=fun i => project q T (k i))
    (U:=fun n i => coeffField q (s n) (U n (k i))) (V:=fun i => coeffField q b (V (k i)))
    Bn B (extended_law reg law) (packed_cont q) rn rl
    (fun i => project_cont q T (k i)) hg hb
    (fun n i => (hn n).source q (s n) T (k i)) (fun i => hl.source q b T (k i))

end DotIntegrals.Regularization
end
