import OddBalance

/- The signed heat price of deleting the farther marks. No hypothesis
about an approximate or limiting transition kernel is used. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {n : ℕ}
    (D : MarkedPRM a P F) (L : Limit.Layer a n)
    (p : Scheme) (μ : FiniteMeasure ℝ) {d : ℝ} {T : ℝ≥0} {E : Set ℝ} {A : ℝ}

noncomputable def retain (d : ℝ) (T : ℝ≥0) (E : Set ℝ) (w : Ω) :=
  snapshot p μ d T (block E (recordTape D L T w))

noncomputable def charge (d : ℝ) (T : ℝ≥0) (E : Set ℝ) (A x : ℝ) (w : Ω) :=
  let B := fun G => response D L p μ d T E G A x (fun _ => Limit.select L (Stable.intensity a)) w
  B E - B univ

theorem retainMeas [F.IsComplete P] (d : ℝ) (T : ℝ≥0) (me : MeasurableSet E) :
    Measurable (retain D L p μ d T E) :=
  (snapshotMeas _ _ _ _).comp ((blockMeas me).comp (recordMeas D L T))

variable [F.IsComplete P]

theorem retainMean (hn : p.n = n) (hc : p.c = mean L)
    (me : MeasurableSet E) (ht : 0 < (T:ℝ)) (hd : 0 < d) (ha : 0 < A) (x : ℝ) :
    let H := fun w => HeatStart.evolve (retain D L p μ d T E w) A x
    let B := charge D L p μ d T E A x
    Integrable H P ∧ Integrable B P ∧
      (∫ w, H w ∂P) = HeatStart.evolve μ (A+(T+d)) x + ∫ w, B w ∂P := by
  let c := HeatStart.evolve μ (A+(T+d)) x
  let V := response D L p μ d T E E A x (observed D L)
  let C := fun G => response D L p μ d T E G A x (fun _ => Limit.select L (Stable.intensity a))
  have e : (fun w => HeatStart.evolve (retain D L p μ d T E w) A x) =ᵐ[P]
      fun w => c + V w - C univ w := by
    filter_upwards [(Limit.boxes D L).1,sparse_history D L] with w hw sp
    exact snapshotBalance L p μ (Limit.boxes D L).2 hn hc hw (sp T) me ht hd ha x
  have hv := responseMean D L p μ d T me me ha x
  have i : Integrable V P := hv.1
  have j : Integrable (C E) P := hv.2.1
  have k : Integrable (C univ) P :=
    (responseMean D L p μ d T me MeasurableSet.univ ha x).2.1
  have h := (integrable_const (μ:=P) c).add i
  refine ⟨(h.sub k).congr e.symm,j.sub k,?_⟩
  dsimp only
  rw [integral_congr_ae e]
  change _ = c + ∫ w, C E w - C univ w ∂P
  erw [integral_sub h k]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const c) i,integral_sub j k]
  have eq : (∫ w, V w ∂P) = (∫ w, C E w ∂P) := hv.2.2
  rw [eq,integral_const,probReal_univ,one_smul,add_sub_assoc]

theorem retainFull (hn : p.n = n) (hc : p.c = mean L)
    (ht : 0 < (T:ℝ)) (hd : 0 < d) (ha : 0 < A) (x : ℝ) :
    let H := fun w => HeatStart.evolve (snapshot p μ d T (recordTape D L T w)) A x
    Integrable H P ∧ (∫ w, H w ∂P) = HeatStart.evolve μ (A+(T+d)) x := by
  have h := retainMean D L p μ hn hc MeasurableSet.univ ht hd ha x
  have eq (M : Tape) : block univ M = M := by
    apply Subtype.ext
    change (M : Measure Point).restrict {z | z.2.1 ∈ (univ : Set ℝ)} = _
    simp
  simpa only [retain,eq,charge,sub_self,integral_zero,add_zero] using And.intro h.1 h.2.2

theorem retainLower (hn : p.n = n) (hc : p.c = mean L)
    (ht : 0 < (T:ℝ)) (hd : 0 < d) (ha : 0 < A) (x y : ℝ) :
    let E := near x y
    let H := fun w => HeatStart.evolve (retain D L p (substart μ E) d T E w) A x
    Integrable H P ∧ oddMean μ (A+(T+d)) x y ≤ ∫ w, H w ∂P := by
  let E := near x y
  let ν := substart μ E
  let H := fun u w => HeatStart.evolve (retain D L p ν d T E w) A u
  let B := fun u => charge D L p ν d T E A u
  have hx := retainMean D L p ν hn hc (nearMeas x y) ht hd ha x
  have hy := retainMean D L p ν hn hc (nearMeas x y) ht hd ha y
  have cmp : (∫ w, B y w ∂P) ≤ ∫ w, B x w ∂P :=
    integral_mono hy.2.1 hx.2.1 fun w =>
      oddCharge p ν d (block E (recordTape D L T w)) T (Limit.boxes D L).2 ha x y
  have pos : 0 ≤ ∫ w, H y w ∂P := integral_nonneg fun _ => HeatStart.nonneg _ _ _
  have ex : (∫ w, H x w ∂P) = HeatStart.evolve ν (A+(T+d)) x + ∫ w, B x w ∂P := hx.2.2
  have ey : (∫ w, H y w ∂P) = HeatStart.evolve ν (A+(T+d)) y + ∫ w, B y w ∂P := hy.2.2
  have ez : HeatStart.evolve ν (A+(T+d)) x - HeatStart.evolve ν (A+(T+d)) y =
      oddMean μ (A+(T+d)) x y := oddStart μ (add_pos ha (add_pos ht hd)) x y
  refine ⟨hx.1,?_⟩
  change _ ≤ ∫ w, H x w ∂P
  linarith only [cmp,pos,ex,ey,ez]

end CriticalGeometry
