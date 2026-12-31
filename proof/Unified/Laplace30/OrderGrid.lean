import Unified.Laplace30.OrderFinite
import Unified.Laplace30.OrderTests
import Unified.Theory12.Diagonal
import Unified.Theory12.ObservedLaw
import Unified.Local16.StrongCoefficient

/-! Passage from the actual half-open cells. The input is convergence in
probability of the determining probes, not convergence of Laplace functions. -/
open MeasureTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder

def cells (A : ℤ → Set ℝ) (l : ℝ) (μ : State) : Lattice.Profile :=
  fun i => (μ (A i) : ℝ) / l

theorem cells_add (A : ℤ → Set ℝ) (l : ℝ) (μ ν : State) :
    cells A l (μ+ν) = cells A l μ + cells A l ν := by
  funext i
  simp only [cells,FunLike.coe_add,Pi.add_apply,NNReal.coe_add,add_div]

theorem cells_smul (A : ℤ → Set ℝ) (l : ℝ) (a : ℝ≥0) (μ : State) :
    cells A l (a • μ) = (a:ℝ) • cells A l μ := by
  funext i
  simp only [cells,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,NNReal.coe_mul,mul_div_assoc]

theorem laplace_order_from_cells (P : Terminal) (f : ℝ → ℝ)
    (D : ℕ → Finset ℤ) (A : ℕ → ℤ → Set ℝ) (l : ℕ → ℝ) (hl : ∀ n, 0 < l n)
    (F : ℕ → Lattice.Profile → ℝ) (hc : ∀ n, Lattice.Conditions (D n) (F n))
    (hpass : ∀ μ, Tendsto (fun n => F n (cells (A n) (l n) μ))
      atTop (𝓝 (value P f μ))) :
    StartConvex (value P f) ∧ Multiplies (value P f) := by
  have hcone (n) (μ : State) : cells (A n) (l n) μ ∈ Lattice.cone (D n) :=
    fun _ _ => div_nonneg (NNReal.coe_nonneg _) (hl n).le
  constructor
  · intro μ ν a b hab
    have hs : (a:ℝ) + (b:ℝ) = 1 := by exact_mod_cast hab
    refine le_of_tendsto_of_tendsto' (hpass _) (((hpass μ).const_mul (a:ℝ)).add
      ((hpass ν).const_mul (b:ℝ))) ?_
    intro n
    rw [cells_add,cells_smul,cells_smul]
    exact (hc n).1.2 (hcone n μ) (hcone n ν) a.coe_nonneg b.coe_nonneg hs
  · intro μ ν
    refine le_of_tendsto_of_tendsto' ((hpass μ).mul (hpass ν)) (hpass _) ?_
    intro n
    rw [cells_add]
    exact (hc n).2 _ (hcone n μ) _ (hcone n ν)


abbrev GridFamily (Ω : Type*) := ℕ → Lattice.Profile → ℝ → Ω → Lattice.Profile
abbrev mesh (k : ℕ) := 1/((k+2:ℕ):ℝ)
abbrev domain (k : ℕ) := Theory12.sites (k+2)
abbrev start (k : ℕ) (μ : State) := cells (Theory12.tile (k+2)) (mesh k) μ

theorem mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity

theorem start_seed (k : ℕ) (μ : State) (i : domain k) :
    start k μ i.val = Theory12.seed (k+2) μ.toMeasure i := rfl

theorem start_nonneg (k : ℕ) (μ : State) : start k μ ∈ Lattice.cone (domain k) :=
  fun _ _ => div_nonneg (NNReal.coe_nonneg _) (mesh_pos k).le

def vector (k : ℕ) (x : Lattice.Profile) : domain k → ℝ := fun i => x i.val

def reading (k : ℕ) (x : Lattice.Profile) : State :=
  Theory12.cellMeasure (Nat.succ_pos (k+1)) (vector k x)

def cellTest (k : ℕ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    SHEUnified.R3.Start (domain k) :=
  ⟨Theory12.avg (k+2) f, fun _ _ => div_nonneg (integral_nonneg hf) (mesh_pos k).le⟩

theorem read_cell (k : ℕ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : Lattice.Profile) (hx : x ∈ Lattice.cone (domain k)) :
    Theory13.laplace (domain k) (mesh k) x (cellTest k f hf).val =
      payoff f (reading k x) := by
  change Real.exp (-(mesh k * ∑ i ∈ domain k, x i * Theory12.avg (k+2) f i)) =
    Real.exp (-(Theory12.observe f (Theory12.cellMeasure (Nat.succ_pos (k+1)) (vector k x))))
  rw [Theory12.observe_cell _ (vector k x) (fun i => hx i.val i.property) f]
  congr 2
  rw [← Finset.sum_attach (domain k) (fun i => x i * Theory12.avg (k+2) f i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mesh k * (x i.val * ((∫ t in Theory12.tile (k+2) i.val, f t) / mesh k)) =
    _ * x i.val
  rw [mul_left_comm, mul_div_cancel₀ _ (mesh_pos k).ne', mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {U : State → Paths.Process Ω} {Y : GridFamily Ω}
    {α γ : ℝ}

def terminal (Y : GridFamily Ω) (T : ℝ≥0) (μ : State) (k : ℕ) (ω : Ω) :=
  reading k (Y k (start k μ) T ω)

/-- k denotes n-2, u and t are deterministic and each a.e. statement
can have its own null set. These are the exact outputs used from lattice-pass. -/
structure GridPass (P : Measure Ω) (U : State → Paths.Process Ω)
    (T : ℝ≥0) (Y : GridFamily Ω) : Prop where
  positive : ∀ k, ∀ x ∈ Lattice.cone (domain k), ∀ t ∈ Icc (0:ℝ) (T:ℝ),
    ∀ᵐ ω ∂P, Y k x t ω ∈ Lattice.cone (domain k)
  measurable : ∀ μ k, Measurable (fun ω => vector k (Y k (start k μ) T ω))
  probes : ∀ μ j, TendstoInMeasure P
    (fun k ω => Theory12.observe (Theory12.probe j) (terminal Y T μ k ω))
    atTop (fun ω => Theory12.observe (Theory12.probe j) (U μ T ω))

omit [IsProbabilityMeasure P] in
/-- The test vector in the finite transform is exactly the cell average. -/
theorem finite_value_eq (h : GridPass P U T Y) (k : ℕ)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (μ : State) :
    Lattice.forward P (domain k) (mesh k) T (Y k) (cellTest k f hf).val (start k μ) =
      ∫ ω, payoff f (terminal Y T μ k ω) ∂P := by
  apply integral_congr_ae
  filter_upwards [h.positive k _ (start_nonneg k μ) T ⟨T.coe_nonneg,le_rfl⟩] with ω hω
  exact read_cell k f hf _ hω

theorem continuous_test_limit (ht : 0 < T) (h : GridPass P U T Y)
    (hm : ∀ μ, Local18.HeatLaw P μ (U μ))
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (μ : State) :
    Tendsto (fun k => Lattice.forward P (domain k) (mesh k) T (Y k)
      (cellTest k f hf).val (start k μ)) atTop (𝓝 (value (laws P U T) f μ)) := by
  have test : Test f ‖f‖ := ⟨f.continuous.measurable,hf,
    fun x => (le_abs_self _).trans (f.norm_coe_le_norm x)⟩
  simp_rw [finite_value_eq h _ f hf μ]
  rw [law_value (U:=U) ht (hm μ) test]
  have hc : Continuous (payoff f) := by
    have co : Continuous (obs f) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
    exact Real.continuous_exp.comp co.neg
  let M : ℕ → Ω → Unit → State := fun k ω _ => terminal Y T μ k ω
  let N : Ω → Unit → State := fun ω _ => U μ T ω
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨r,_,hr⟩ := Theory12.joint_weak_subseq (P:=P) (M:=M) (N:=N)
    (fun _ j => h.probes μ j) (s ∘ φ) hφ
  refine ⟨φ ∘ r,?_⟩
  have me (k : ℕ) : Measurable (fun ω => payoff f (terminal Y T μ k ω)) :=
    (hc.comp (Theory12.continuous_cell (Nat.succ_pos (k+1)))).measurable.comp
      (h.measurable μ k)
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    (fun n => (me (s (φ (r n)))).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    rw [payoff,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact test.payoff_le _
  · filter_upwards [hr] with ω hw
    exact (hc.tendsto _).comp (tendsto_pi_nhds.mp hw ())

open Classical in
def activity (A : Set ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  if mesh k * (i:ℝ) + mesh k / 2 ∈ A then 1 else 0

theorem activity_binary (A : Set ℝ) (k : ℕ) :
    ∀ i ∈ domain k, activity A k i = 0 ∨ activity A k i = 1 := by
  intro i _
  unfold activity
  split <;> simp

def GridComparison (P : Measure Ω) (b : Local16.Strong.Fixed α)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hu : γ < 1)
    (T : ℝ≥0) (Y : GridFamily Ω) : Prop :=
  ∀ k (f : SHEUnified.R3.Start (domain k)) n,
    Lattice.Comparison P (Lattice.model (represents_kappa b.pos ha ha' hg hu)
      (mesh_pos k) ha (activity b.A k) (activity_binary b.A k) n)
      b.ξ γ T (Y k) f

theorem continuum_laplace (b : Local16.Strong.Fixed α)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hu : γ < 1)
    (ht : 0 < T) (h : GridPass P U T Y)
    (hc : GridComparison P b ha ha' hg hu T Y)
    (hm : ∀ μ, Local18.HeatLaw P μ (U μ))
    {f : ℝ → ℝ} {L : ℝ} (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ L)
    (hdec : UniformDecay {f}) (hd : Set.Finite {x | ¬ ContinuousAt f x}) :
    StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f) := by
  obtain ⟨hf,D,hD⟩ := finite_discontinuities hn hb hd
  refine order_finitely_discontinuous (laws_probability ht hm) (laws_mean ht hm)
    hf hdec D hD ?_
  intro g hg' _ cg
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g cg L hg'.norm
  refine laplace_order_from_cells (laws P U T) g domain
    (fun k => Theory12.tile (k+2)) mesh mesh_pos
    (fun k => Lattice.forward P (domain k) (mesh k) T (Y k)
      (cellTest k G hg'.nonneg).val) ?_ (continuous_test_limit ht h hm G hg'.nonneg)
  intro k
  exact Lattice.lattice_dual_proof (mesh_pos k) b.pos ha ha' hg hu ht
    (activity b.A k) (activity_binary b.A k) _ (Y k) (h.positive k)
    (hc k (cellTest k G hg'.nonneg))

end Unified.Laplace30.DualOrder
