import Group07.Cells
import Group07.SimpleGraph
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

variable {D : PlaneNoise P F k} {s : ℝ≥0} {R : Set Plane}

/-- Two elementary integrands, written on the same ordered cells.
The two columns are individual sums, without any assumption on their
difference, independence, orthogonality, moments or convergence. -/
inductive PairedCells (D : PlaneNoise P F k) (T : ℕ) :
    ℝ≥0 → Set Plane → (Bool → Lp (H T) 2 (P.prod (Clock.spaceTime T))) →
      (Bool → Lp (H T) 2 P) → Prop where
  | zero : PairedCells D T 0 ∅ 0 0
  | add {G J : Bool → Lp (H T) 2 (P.prod (Clock.spaceTime T))}
      {U Z B : Bool → Lp (H T) 2 P} {s t : ℝ≥0} {R S : Set Plane}
      (prev : PairedCells D T s R G U) (ht : s ≤ t)
      (ms : MeasurableSet S) (fs : planeArea S ≠ ∞)
      (hs : ∀ p ∈ S, (t:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ)) (hd : Disjoint R S)
      (adapt : ∀ i, ∃ β : Ω → H T, Measurable[F t] β ∧ β =ᵐ[P] B i)
      (input : ∀ i, ∀ᵐ p ∂P.prod (Clock.spaceTime T), J i p =
        S.indicator (fun _ => B i p.1) p.2 + G i p)
      (output : ∀ i, ∀ᵐ ω ∂P, Z i ω = (((D.count S ω:ℝ) - countRate k S) / k) • B i ω) :
      PairedCells D T t (R ∪ S) J (U+Z)

variable {A : Bool → Lp (H T) 2 (P.prod (Clock.spaceTime T))}
  {V₀ : Bool → Lp (H T) 2 P}

theorem paired_column (h : PairedCells D T s R A V₀) (i : Bool) :
    OrderedCells D T s R (A i) (V₀ i) := by
  induction h with
  | zero => exact OrderedCells.zero
  | @add G J U Z B s t R S _ ht ms fs hs hd adapt input output ih =>
    exact OrderedCells.add (B:=B i) (Z:=Z i) ih ht ms fs hs hd (adapt i) (input i) (output i)

theorem paired_difference (h : PairedCells D T s R A V₀) :
    OrderedCells D T s R (A true - A false) (V₀ true - V₀ false) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply,sub_zero]
    exact OrderedCells.zero
  | @add G J U Z B s t R S _ ht ms fs hs hd adapt input output ih =>
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    refine OrderedCells.add (B:=B true - B false) (Z:=Z true - Z false) ih ht ms fs hs hd ?_ ?_ ?_
    · obtain ⟨f,hf,ef⟩ := adapt true
      obtain ⟨g,hg,eg⟩ := adapt false
      exact ⟨f-g,hf.sub hg,(ef.sub eg).trans (Lp.coeFn_sub _ _).symm⟩
    · have hb : ∀ᵐ p ∂P.prod (Clock.spaceTime T),
          (B true - B false) p.1 = B true p.1 - B false p.1 :=
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub (B true) (B false))
      filter_upwards [input true,input false,Lp.coeFn_sub (J true) (J false),
        Lp.coeFn_sub (G true) (G false),hb] with p h1 h2 h3 h4 h5
      rw [h3,h4,Pi.sub_apply,Pi.sub_apply,h1,h2,h5,add_sub_add_comm]
      by_cases hx : p.2 ∈ S <;> simp [hx]
    · filter_upwards [output true,output false,Lp.coeFn_sub (Z true) (Z false),
        Lp.coeFn_sub (B true) (B false)] with ω h1 h2 h3 h4
      rw [h3,h4,Pi.sub_apply,Pi.sub_apply,h1,h2,smul_sub]

variable {G : Lp (H T) 2 (P.prod (Clock.spaceTime T))}
  {J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))}
  {Z : ℕ → Lp (H T) 2 P}

def CommonGrids (D : PlaneNoise P F k) (T : ℕ)
    (J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))) (Z : ℕ → Lp (H T) 2 P) : Prop :=
  ∀ i j : ℕ, ∃ s R, PairedCells D T s R
    (fun b => if b then J i else J j) (fun b => if b then Z i else Z j)

theorem prm_graph [IsProbabilityMeasure P] (hk : 0 < k)
    (grid : CommonGrids D T J Z) (hJ : Tendsto J atTop (𝓝 G))
    {M : Ω → H T} (hy : TendstoInMeasure P (fun j ω => Z j ω) atTop M) :
    ∃ Y : Lp (H T) 2 P, (Y : Ω → H T) =ᵐ[P] M ∧
      (G,Y) ∈ closure {q | SimpleCount P (Clock.spaceTime T) T k D.count q.1 q.2} := by
  refine count_graph_limit hk ?_ ?_ hJ hy
  · intro j
    obtain ⟨_,_,h⟩ := grid j j
    exact (ordered_to_simple (paired_column h true)).1
  · intro i j
    obtain ⟨_,_,h⟩ := grid i j
    exact (ordered_to_simple (paired_difference h)).1

/-- A direct compensated integral specified by predictable elementary
approximations. Convergence of the outputs is only in probability. -/
def NativeMild (D : PlaneNoise P F k) (μ : FiniteMeasure ℝ) (b : Scheme 2)
    (hk : 0 < k) (γ : ℝ) (v : Paths.Field Ω) (T : ℕ) : Prop :=
  ∃ (G : Lp (H T) 2 (P.prod (Clock.spaceTime T)))
    (J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))) (Z : ℕ → Lp (H T) 2 P)
    (M : Ω → H T),
    (∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2) ∧
    CommonGrids D T J Z ∧ Tendsto J atTop (𝓝 G) ∧
    TendstoInMeasure P (fun j ω => Z j ω) atTop M ∧
    ∀ᵐ ω ∂P, ((deterministic T μ hk + M ω : H T) : Plane → ℝ) =ᵐ[Clock.spaceTime T]
      value (slices v ω)

theorem native_count_shots [IsProbabilityMeasure P] {μ : FiniteMeasure ℝ}
    {b : Scheme 2} {hk : 0 < k} (hs : NativeMild D μ b hk γ v T) :
    CountShots P D.count μ b hk γ v T := by
  obtain ⟨G,J,Z,M,hG,grid,hJ,hy,hX⟩ := hs
  obtain ⟨Y,hY,hI⟩ := prm_graph hk grid hJ hy
  refine count_shots_of_graph hG hI ?_
  filter_upwards [hX,hY] with ω h1 h2
  rw [h2]
  exact h1

theorem native_count_equation [IsProbabilityMeasure P] {μ : FiniteMeasure ℝ}
    {b : Scheme 2} {hk : 0 < k} (hp : Paths.PredictableField F.predictable v)
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : NativeMild D μ b hk γ v T) :
    CountEquation P D.count μ b hk γ v T := by
  obtain ⟨G,J,Z,M,hG,grid,hJ,hy,hX⟩ := hs
  obtain ⟨Y,hY,hI⟩ := prm_graph hk grid hJ hy
  refine count_of_closure hG hI ?_
  filter_upwards [hX,hY,X_ae T hp (path_rep hv)] with ω h1 h2 h3
  rw [h2]
  exact Lp.ext (h3.trans h1.symm)

end SHEUnified.K2

#check SHEUnified.K2.paired_column
#print axioms SHEUnified.K2.paired_column
#check SHEUnified.K2.paired_difference
#print axioms SHEUnified.K2.paired_difference
#check SHEUnified.K2.prm_graph
#print axioms SHEUnified.K2.prm_graph
#check SHEUnified.K2.native_count_shots
#print axioms SHEUnified.K2.native_count_shots
#check SHEUnified.K2.native_count_equation
#print axioms SHEUnified.K2.native_count_equation
