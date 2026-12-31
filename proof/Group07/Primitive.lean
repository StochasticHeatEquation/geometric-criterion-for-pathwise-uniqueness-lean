import Group07.CountDensity
import Group07.Original
import Group07.Atomic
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

/-- Finite-stage specification only. The domain contains predictable rectangles.
The integral of a simple field is its finite compensated sum with respect to D.
No continuity, density, stochastic isometry, limit or closed graph is specified. -/
structure ElementaryMap (D : PlaneNoise P F k) (T : ℕ) where
  dom : Submodule ℝ (Lp (H T) 2 (P.prod (Clock.spaceTime T)))
  blocks : HasBlocks P F T dom
  sum : dom →ₗ[ℝ] Lp (H T) 2 P
  repr : ∀ f : dom, ∃ s R, OrderedCells D T s R f.val (sum f)

variable {D : PlaneNoise P F k} (L : ElementaryMap D T)
namespace ElementaryMap

theorem simple (x : L.dom) :
    SimpleCount P (Clock.spaceTime T) T k D.count x.val (L.sum x) := by
  obtain ⟨_,_,h⟩ := L.repr x
  exact (ordered_to_simple h).1

/-- The same ordered-sum rule applied to the difference on the elementary
subspace. There is no extra second-moment assumption for differences. -/
theorem subtract (x y : L.dom) :
    SimpleCount P (Clock.spaceTime T) T k D.count (x.val-y.val) (L.sum x-L.sum y) := by
  rw [← map_sub]
  exact L.simple (x-y)

variable [IsProbabilityMeasure P] (b : Scheme 2) (hk : 0 < k) (h : Admissible 2 γ)
  (hp : Paths.PredictableField F.predictable v)

def Approx (Y : Lp (H T) 2 P) : Prop :=
  ∃ J : ℕ → L.dom,
    Tendsto (fun j => (J j).val) atTop (𝓝 ((scalarKernel_mem (P:=P) T b h k hp).toLp _)) ∧
    Tendsto (fun j => L.sum (J j)) atTop (𝓝 Y)

include hk in
theorem extend_exists : ∃ Y, L.Approx b h hp Y := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (kernel_in_domain b h k hp L.blocks)
  let J : ℕ → L.dom := fun j => ⟨f j,hf j⟩
  obtain ⟨Y,hY,_⟩ := count_graph_exists hk (J:=f) (Z:=fun j => L.sum (J j))
    (fun j => L.simple (J j)) (fun i j => L.subtract (J i) (J j)) ht
  exact ⟨Y,J,ht,hY⟩

include hk in
theorem extend_unique {Y W : Lp (H T) 2 P}
    (hY : L.Approx b h hp Y) (hW : L.Approx b h hp W) : Y = W := by
  obtain ⟨u,hu,hu'⟩ := hY
  obtain ⟨w,hw,hw'⟩ := hW
  have hlim := ((hu'.sub hw').norm.pow 2)
  have hlim' := (tendsto_const_nhds (x:=(2:ℝ))).mul ((hu.sub hw).norm.pow 2)
  have he := tendsto_nhds_unique hlim (hlim'.congr fun i =>
    (cells_moments (of_countSum hk (simple_count_sum hk (L.subtract (u i) (w i))))).2.symm)
  exact sub_eq_zero.mp (by simpa using he)

def integral (L : ElementaryMap D T) (b : Scheme 2) (hk : 0 < k)
    (h : Admissible 2 γ) (hp : Paths.PredictableField F.predictable v) : Lp (H T) 2 P :=
  (L.extend_exists b hk h hp).choose

theorem graph :
    ((scalarKernel_mem (P:=P) T b h k hp).toLp _,L.integral b hk h hp) ∈
      closure {q | SimpleCount P (Clock.spaceTime T) T k D.count q.1 q.2} := by
  obtain ⟨J,hJ,hY⟩ := (L.extend_exists b hk h hp).choose_spec
  exact mem_closure_iff_seq_limit.mpr ⟨fun j => ((J j).val,L.sum (J j)),
    fun j => L.simple (J j),hJ.prodMk_nhds hY⟩

/-- Only the scalar equation is assumed about v, for the extended
compensated integral of the clipped heat kernel. -/
def Solves (μ : FiniteMeasure ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime T, (v z.1.toNNReal ω z.2 : ℝ) =
    HeatStart.evolve μ (z.1 + 1/(k:ℝ)) z.2 + L.integral b hk h hp ω z

variable {μ : FiniteMeasure ℝ}

theorem repr_eq (hs : L.Solves b hk h hp μ) :
    ∀ᵐ ω ∂P, ((deterministic T μ hk + L.integral b hk h hp ω : H T) : Plane → ℝ)
      =ᵐ[Clock.spaceTime T] value (slices v ω) := by
  filter_upwards [hs] with ω hw
  filter_upwards [hw,Lp.coeFn_add (deterministic T μ hk) (L.integral b hk h hp ω),
    deterministic_ae T μ hk] with z hz h1 h2
  rw [h1,Pi.add_apply,h2]
  exact hz.symm

theorem shots (hs : L.Solves b hk h hp μ) : CountShots P D.count μ b hk γ v T :=
  count_shots_of_graph (scalarKernel_mem (P:=P) T b h k hp).coeFn_toLp
    (L.graph b hk h hp) (L.repr_eq b hk h hp hs)

theorem count_eq (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : L.Solves b hk h hp μ) : CountEquation P D.count μ b hk γ v T := by
  refine count_of_closure (scalarKernel_mem (P:=P) T b h k hp).coeFn_toLp
    (L.graph b hk h hp) ?_
  filter_upwards [L.repr_eq b hk h hp hs,X_ae T hp (path_rep hv)] with ω h1 h2
  exact Lp.ext (h2.trans h1.symm)

theorem atomic (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : L.Solves b hk h hp μ) : AtomicOn P μ b hk γ v T := by
  obtain ⟨J,hJ,hY⟩ := (L.extend_exists b hk h hp).choose_spec
  refine ⟨fun j => L.sum (J j),fun j => ‖(J j).val‖^2,fun j =>
    simple_count_sum hk (L.simple (J j)),?_,?_,?_⟩
  · intro ε hε
    obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp hJ.cauchySeq (Real.sqrt ε)
      (Real.sqrt_pos.mpr hε)
    refine ⟨j,fun l hl r hr =>
      ⟨‖(J l).val - (J r).val‖^2,simple_count_sum hk (L.subtract (J l) (J r)),?_⟩⟩
    have hlt := hj l hl r hr
    rw [dist_eq_norm] at hlt
    exact (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hε.le)
  · have he := ENNReal.tendsto_ofReal (hJ.norm.pow 2)
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
      kernel_energy b hp (scalarKernel_mem (P:=P) T b h k hp).coeFn_toLp] at he
    exact he
  · refine (tendstoInMeasure_of_tendsto_Lp hY).congr (fun _ => EventuallyEq.rfl) ?_
    filter_upwards [L.repr_eq b hk h hp hs,X_ae T hp (path_rep hv)] with ω h1 h2
    have eq : X T v ω = deterministic T μ hk + L.integral b hk h hp ω := Lp.ext (h2.trans h1.symm)
    simp [eq,integral]

end ElementaryMap

section Family
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}

/-- The original direct interface. In particular, no approximation sequence,
graph membership, common refinement, norm bound or probabilistic convergence
is assumed of the solution. Only finite elementary integration and the scalar
equation for its uniquely determined L² extension are inputs. -/
theorem integral_stage_driver
    (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (M : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T → ElementaryMap (D n hn) T)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ) (hT : 0 < T),
      (M n hn T hT).Solves b (by omega : 0 < n) h (hp n hn) μ) :
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    DriverForm Pn Fn μ γ u 2 b ∧ OriginalDriver Pn Fn μ γ u 2 b ∧
    ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      AtomicOn (Pn n) μ b (by omega : 0 < n) γ (u n) T := by
  have raw (n) (hn : 2 ≤ n) (T) (hT : 0 < T) :=
    (M n hn T hT).shots b (by omega : 0 < n) h (hp n hn) (hs n hn T hT)
  have hv (n) (hn : 2 ≤ n) := (count_shots_inputs (hk:=(by omega : 0 < n)) (hp n hn) hn (raw n hn)).1
  exact ⟨hv,DriverForm.Direct (fun n hn => (D n hn).count)
      (fun n hn T hT => (M n hn T hT).count_eq b (by omega : 0 < n) h (hp n hn)
        (hv n hn) (hs n hn T hT)),
    OriginalDriver.Direct (fun n hn => (D n hn).count) raw,
    fun n hn T hT => (M n hn T hT).atomic b (by omega : 0 < n) h (hp n hn)
      (hv n hn) (hs n hn T hT)⟩

end Family

end SHEUnified.K2

#check SHEUnified.K2.ElementaryMap.simple
#print axioms SHEUnified.K2.ElementaryMap.simple
#check SHEUnified.K2.ElementaryMap.subtract
#print axioms SHEUnified.K2.ElementaryMap.subtract
#check SHEUnified.K2.ElementaryMap.extend_exists
#print axioms SHEUnified.K2.ElementaryMap.extend_exists
#check SHEUnified.K2.ElementaryMap.extend_unique
#print axioms SHEUnified.K2.ElementaryMap.extend_unique
#check SHEUnified.K2.ElementaryMap.graph
#print axioms SHEUnified.K2.ElementaryMap.graph
#check SHEUnified.K2.ElementaryMap.shots
#print axioms SHEUnified.K2.ElementaryMap.shots
#check SHEUnified.K2.ElementaryMap.count_eq
#print axioms SHEUnified.K2.ElementaryMap.count_eq
#check SHEUnified.K2.ElementaryMap.atomic
#print axioms SHEUnified.K2.ElementaryMap.atomic
#check SHEUnified.K2.integral_stage_driver
#print axioms SHEUnified.K2.integral_stage_driver
