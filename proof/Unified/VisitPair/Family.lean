import Unified.VisitPair.Errors

/- The leading constants are selected once, before all regularizations,
observation slots, starts and physical spaces.  Bounds are required only for
the two short tests actually used.  A trial always has a single W or N. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16 G23.Sampling

universe w

structure Trial (α γ : ℝ) where
  Ω : Type w
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 ms
  [complete : F.IsComplete P]
  [right : F.IsRightContinuous]
  d : ClockRoot.Driver P F α
  b : Strong.Fixed α
  μ : State
  ν : State
  supp : supported ν
  size : total ν ≤ 1
  X : Paths.Process Ω
  Y : Paths.Process Ω
  v : Paths.Field Ω
  v' : Paths.Field Ω
  x : SchemePath d b.scheme γ (μ+ν) X v
  y : SchemePath d b.scheme γ μ Y v'

attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

abbrev Slot := Icc (1:ℝ≥0) 2 × Ioc (0:ℝ) 1

variable {α γ H C₂ a L A E c C R ε B U : ℝ}

def Near (p : Trial.{w} α γ → Prop) : Prop :=
  ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ t, Within δ r t.b.ξ t.b.A → p t

theorem Near.both {p q : Trial.{w} α γ → Prop}
    (hp : Near p) (hq : Near q) : Near (fun t => p t ∧ q t) := by
  obtain ⟨δ,r,hδ,hr,h⟩ := hp
  obtain ⟨η,s,hη,hs,g⟩ := hq
  exact ⟨min δ η,max r s,lt_min hδ hη,hr.trans_le (le_max_left _ _),fun t ht =>
    ⟨h t (ht.weaken (min_le_left _ _) (le_max_left _ _)),
     g t (ht.weaken (min_le_right _ _) (le_max_right _ _))⟩⟩

theorem Near.map {p q : Trial.{w} α γ → Prop} (hp : Near p)
    (h : ∀ t, p t → q t) : Near q := by
  obtain ⟨δ,r,hδ,hr,g⟩ := hp
  exact ⟨δ,r,hδ,hr,fun t ht => h t (g t ht)⟩

theorem Near.list {p : Slot → Trial.{w} α γ → Prop} (h : ∀ v, Near (p v))
    (xs : List Slot) : Near (fun t => ∀ v ∈ xs, p v t) := by
  induction xs with
  | nil => exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ v hv => (List.not_mem_nil hv).elim⟩
  | cons v xs ih =>
    apply ((h v).both ih).map
    intro t ht x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ht.1
    · exact ht.2 _ hx

def ModifiedInput (α γ H C₂ A E : ℝ) : Prop :=
  Near fun t : Trial.{w} α γ =>
    heat (2*H+4) 0 t.μ ≤ C₂ → 0 < total t.ν → ∀ ε ∈ Icc (0:ℝ) E,
      A*total t.ν ≤ inc t.P t.X t.Y 1 (firstTest H ε)

def ShortInput (α γ a L : ℝ) : Prop :=
  ∀ (s : ℝ≥0), s ∈ Icc (1:ℝ≥0) 2 → ∀ f : State → ℝ,
    ((∃ c : ℝ, 0 < c ∧ f = cutTest c) ∨
      (∃ R ε η : ℝ, 8 ≤ R ∧ 0 < ε ∧ η ∈ Ioc (0:ℝ) 1 ∧ f = halfTest R ε η)) →
    ∀ δ : ℝ, 0 < δ → Near fun t : Trial.{w} α γ =>
      0 < total t.ν → shortRequest t.P t.X t.Y s f L a (total t.ν) δ

def LocalInput (α γ H C R ε B : ℝ) : Prop :=
  ∀ v : Slot, ∀ e : ℝ, 0 < e → Near fun t : Trial.{w} α γ =>
    heat H 0 t.μ ≤ C → 0 < total t.ν →
      B*total t.ν - e ≤ localized t.P t.X t.Y v.1.val R ε v.2.val

def FirstWindow (α γ H C₂ c C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → Near fun t : Trial.{w} α γ =>
    heat (2*H+4) 0 t.μ ≤ C₂ →
      c*total t.ν - e ≤ firstObs t.P t.X t.Y H C c

def SecondWindow (α γ H C R B U : ℝ) : Prop :=
  ∀ xs : List Slot, ∀ e : ℝ, 0 < e → Near fun t : Trial.{w} α γ =>
    ∀ v ∈ xs, heat H 0 t.μ ≤ C →
      B*v.2.val*total t.ν - e ≤ secondObs t.P t.X t.Y v.1.val R U v.2.val

theorem first_uniform (hH : 32 ≤ H) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (modi : ModifiedInput.{w} α γ H C₂ A E) (sh : ShortInput.{w} α γ a L)
    (k : FirstCut A E (heatKernel H 0) L) : FirstWindow.{w} α γ H C₂ k.c k.U := by
  intro e he
  let δ := e/(Real.exp 1 * k.c)
  have hp := mul_pos (Real.exp_pos 1) k.low
  have hd : 0 < δ := div_pos he hp
  have z := sh 1 (by constructor <;> norm_num) (cutTest k.c) (Or.inl ⟨k.c,k.low,rfl⟩) δ hd
  unfold ModifiedInput at modi
  apply (modi.both z).map
  intro t ht hm
  rw [show e = firstError k.c δ from (mul_div_cancel₀ _ hp.ne').symm]
  exact first_same_input (b:=t.b) t.x t.y hH ha hL hd.le k hm t.supp t.size
    (fun _ _ _ => ht.1 hm) ht.2

theorem second_uniform (ha : 0 ≤ a) (hL : 0 ≤ L)
    (loc : LocalInput.{w} α γ H C R ε B) (sh : ShortInput.{w} α γ a L)
    (hr : 8 ≤ R) (hε : 0 < ε) {K : ℝ} (hk : 0 < K)
    (hcut : 2*Real.exp (-K)*L ≤ B/2) :
    SecondWindow.{w} α γ H C R (B/2) (2*K+2*K/ε) := by
  intro xs e he
  let δ := e/(1+2*Real.exp (-K))
  have hp : 0 < 1 + 2*Real.exp (-K) := by positivity
  have hd : 0 < δ := div_pos he hp
  apply Near.list
  intro v
  have z := sh v.1.val v.1.property (halfTest R ε v.2.val)
    (Or.inr ⟨R,ε,v.2.val,hr,hε,v.2.property,rfl⟩) δ hd
  apply ((loc v δ hd).both z).map
  intro t ht hm
  have hz : secondError K v.2.val δ δ ≤ e := by
    rw [secondError, ← one_add_mul, show (1 + 2*Real.exp (-K))*δ = e from
      (mul_div_cancel₀ _ hp.ne')]
    exact mul_le_of_le_one_left he.le v.2.property.2
  exact (sub_le_sub_left hz _).trans
    (second_same_input (b:=t.b) t.x t.y hm t.supp t.size v.1.property v.2.property
      ha hL hd.le hd.le hr hε hk hcut (fun _ _ _ h _ _ => ht.1 hm h) ht.2)

/-- Conditional two-visits-proof, in ordinary units.  The three inputs
are the corresponding three Laplace lemmas, restricted to the tests used. -/
theorem two_visits (hH : 32 ≤ H) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (sh : ShortInput.{w} α γ a L)
    (modi : ∀ C₂ : ℝ, 0 < C₂ → ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E)
    (loc : ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B) :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ c C, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
      ∃ R B U, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ SecondWindow.{w} α γ H C R B U := by
  intro C₂ hc
  obtain ⟨A,E,hA,hE,m⟩ := modi C₂ hc
  obtain ⟨k⟩ := first_constants hA hE (heatKernel_nonneg H 0) hL
  obtain ⟨R,ε,B,hr,hε,hb,l⟩ := loc k.U k.upper
  obtain ⟨K,hk,cut⟩ := second_constants hb hL
  exact ⟨k.c,k.U,k.low,k.upper,first_uniform hH ha hL m sh k,R,B/2,2*K+2*K/ε,hr,
    half_pos hb,by positivity,second_uniform ha hL l sh hr hε hk cut⟩

end Unified.VisitPair
