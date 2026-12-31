import Unified.CoupleWhitePaths

/-! Pullback as an isometry on the field and output spaces. The white noise
identity is only almost sure for each set. A grid uses finitely many such
sets and needs no simultaneous choice of versions on all rectangles. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple.White

section
variable {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
    {M : Measure A} {R : Measure C} {v : C → A}

def pull (hv : MeasurePreserving v R M) : Lp ℝ 2 M →ₗᵢ[ℝ] Lp ℝ 2 R :=
  Lp.compMeasurePreservingₗᵢ ℝ v hv

theorem pull_class (hv : MeasurePreserving v R M) {g : A → ℝ} {k : C → ℝ}
    (hg : MemLp g 2 M) (hk : MemLp k 2 R) (he : g ∘ v =ᵐ[R] k) :
    pull hv (hg.toLp g) = hk.toLp k := by
  apply Lp.ext
  have ha : (fun y => (hg.toLp g : A → ℝ) (v y)) =ᵐ[R] g ∘ v :=
    hv.quasiMeasurePreserving.ae hg.coeFn_toLp
  exact (Lp.coeFn_compMeasurePreserving (hg.toLp g) hv).trans
    (ha.trans (he.trans hk.coeFn_toLp.symm))
end

open Shift.Transport (μ)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ}
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {f : Δ → Ω} (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)

def grid (a : GridRep P F) : GridRep Q G where
  count := a.count
  grid := a.grid
  data i :=
    { count := (a.data i).count
      cell := (a.data i).cell
      coeff := fun k ω => (a.data i).coeff k (f ω)
      measurable := fun k => ((a.data i).measurable k).comp (ha _)
      squareIntegrable := fun k => ((a.data i).squareIntegrable k).comp_measurePreserving hf }

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W : WhiteNoise P F} {V : WhiteNoise Q G}

omit [IsProbabilityMeasure P] in
include hf in
theorem product_map : MeasurePreserving (Prod.map id (Prod.map f id)) (μ Q) (μ P) :=
  (MeasurePreserving.id _).prod (hf.prod (MeasurePreserving.id _))

theorem grid_field (a : GridRep P F) :
    pull (product_map hf) a.field = (grid hf ha a).field :=
  pull_class (product_map hf) (a.grid.field_memLp a.data)
    ((grid hf ha a).grid.field_memLp (grid hf ha a).data) (ae_of_all _ fun _ => rfl)

theorem grid_value (he : ∀ A, (fun ω => W.value A (f ω)) =ᵐ[Q] V.value A)
    (a : GridRep P F) :
    pull hf (a.value W) = (grid hf ha a).value V := by
  refine pull_class hf (a.grid.memLp_integral a.data W)
    ((grid hf ha a).grid.memLp_integral (grid hf ha a).data V) ?_
  have h₀ (i : Fin a.count) (k : Fin (a.data i).count) :=
    he (((a.data i).cell k).rectangle (a.grid.left i) (a.grid.right i))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h₀ i))] with ω hω
  simp only [Function.comp_apply,grid,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hω i k]

include hf in
theorem predictable_lift (he : ∀ A, (fun ω => W.value A (f ω)) =ᵐ[Q] V.value A)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H)
    (hi : MemLp (zeroExtendField H) 2 (μ P))
    (hj : MemLp (zeroExtendField (fun t ω => H t (f ω))) 2 (μ Q)) :
    (fun ω => (predictableIntegral W h hi : Ω → ℝ) (f ω)) =ᵐ[Q]
      (predictableIntegral V (white_pred ha h) hj : Δ → ℝ) := by
  have hz : hi.toLp _ ∈ closure (range (GridRep.field (P := P) (F := F))) := h.mem_closure hi
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose a hA using hz
  have ht : Tendsto (fun n => (a n).field) atTop (𝓝 (hi.toLp _)) := by simpa only [hA] using hlim
  have heq : pull (product_map hf) (hi.toLp _) = hj.toLp _ :=
    pull_class (product_map hf) hi hj (ae_of_all _ fun _ => rfl)
  have ht' : Tendsto (fun n => (grid hf ha (a n)).field) atTop (𝓝 (hj.toLp _)) := by
    simp_rw [← grid_field,← heq]
    exact ((pull (product_map hf)).continuous.tendsto _).comp ht
  have hx := Shift.WhiteTransport.grid_limit W (h.mem_closure hi) ht
  have hy := Shift.WhiteTransport.grid_limit V ((white_pred ha h).mem_closure hj) ht'
  have eq : pull hf (predictableIntegral W h hi) =
      predictableIntegral V (white_pred ha h) hj := by
    refine tendsto_nhds_unique ?_ hy
    simp_rw [← grid_value hf ha he]
    exact ((pull hf).continuous.tendsto _).comp hx
  rw [← eq]
  exact (Lp.coeFn_compMeasurePreserving _ hf).symm

end Unified.Couple.White
