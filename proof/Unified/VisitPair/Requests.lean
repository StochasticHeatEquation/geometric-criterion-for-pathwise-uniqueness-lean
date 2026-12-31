import Unified.VisitPair.Family
import Unified.VisitPair.UnitBridge

/- A request records the actual positive shortfall of an observation.
A real-valued index with a witness can be combined with G23 lists in any
universe, even when physical spaces have larger universes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace Unified.VisitPair
open G23.Sampling Local18.Focus
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

universe w j
variable {α γ H C₂ c C R B U k u : ℝ}

def request (ok : Trial.{w} α γ → Prop) (gap₀ : Trial.{w} α γ → ℝ)
    (h : ∀ e : ℝ, 0 < e → Near fun t => ok t → gap₀ t ≤ e)
    (k u M a : ℝ) (hu : 0 < u) (hm : 0 ≤ M) (ha : 0 < a) : Profile.{j} where
  Θ := ULift.{j} ℝ
  k := k
  s := u
  s_pos := hu
  c := a
  c_pos := ha
  M := M
  M_nonneg := hm
  eligible ξ A θ _ := ∃ t : Trial.{w} α γ, t.b.ξ = ξ ∧ t.b.A = A ∧ ok t ∧
    θ.down = max 0 (gap₀ t)
  error _ _ θ _ := θ.down
  small e he := by
    obtain ⟨δ,r,hd,hr,g⟩ := h e he
    refine ⟨δ,r,hd,hr,?_⟩
    rintro ξ A θ y hp hδ hc _ ⟨t,hξ,hA,h₀,ht⟩
    rw [ht, abs_of_nonneg (le_max_left _ _)]
    apply max_le he.le
    apply g t _ h₀
    rw [hξ,hA]
    exact ⟨hp,hδ,hc⟩

def FirstWindow.requestOne (h : FirstWindow.{w} α γ H C₂ c C) (k u M a : ℝ)
    (hu : 0 < u) (hm : 0 ≤ M) (ha : 0 < a) : Profile.{j} :=
  request (fun t : Trial.{w} α γ => heat (2*H+4) 0 t.μ ≤ C₂)
    (fun t => c*total t.ν - firstObs t.P t.X t.Y H C c)
    (fun e he => (h e he).map fun _ h₀ h₁ => sub_le_comm.mp (h₀ h₁)) k u M a hu hm ha

def SecondWindow.requestTwo (h : SecondWindow.{w} α γ H C R B U)
    (v : Slot) (k u M a : ℝ) (hu : 0 < u) (hm : 0 ≤ M) (ha : 0 < a) : Profile.{j} :=
  request (fun t : Trial.{w} α γ => heat H 0 t.μ ≤ C)
    (fun t => B*v.2.val*total t.ν - secondObs t.P t.X t.Y v.1.val R U v.2.val)
    (fun e he => (h [v] e he).map fun _ h₀ h₁ =>
      sub_le_comm.mp (h₀ v (by simp) h₁)) k u M a hu hm ha

def RequestBound (q : Profile.{j}) (ξ : ℝ) (A : Set ℝ) (e : ℝ) :=
  ∀ θ y, Eligible q ξ A θ y → |q.original ξ A θ y| ≤ e

variable {ξ x M e : ℝ} {A : Set ℝ}

theorem request_bound {ok : Trial.{w} α γ → Prop} {d : Trial.{w} α γ → ℝ}
    {h : ∀ e : ℝ, 0 < e → Near fun t => ok t → d t ≤ e} {hu : 0 < u} {hm : 0 ≤ M}
    (r : RequestBound (request.{w,j} ok d h k u M 1 hu hm zero_lt_one) ξ A e)
    (hx : |x| ≤ M) (t : Trial.{w} α γ) (hξ : t.b.ξ = ξ/u^k)
    (hA : t.b.A = zoom u x A) (ht : ok t) : d t ≤ e := by
  have a := r (ULift.up (max 0 (d t))) x ⟨hx,t,hξ,hA,ht,rfl⟩
  change |1*max 0 (d t)| ≤ e at a
  rw [one_mul,abs_of_nonneg (le_max_left _ _)] at a
  exact (le_max_right _ _).trans a

theorem second_request_use {h : SecondWindow.{w} α γ H C R B U} {v : Slot}
    {hu : 0 < u} {hm : 0 ≤ M}
    (r : RequestBound (SecondWindow.requestTwo.{w,j} h v k u M 1 hu hm zero_lt_one) ξ A e)
    (hx : |x| ≤ M) (t : Trial.{w} α γ) (hξ : t.b.ξ = ξ/u^k)
    (hA : t.b.A = zoom u x A) (ht : heat H 0 t.μ ≤ C) :
    B*v.2.val*total t.ν - e ≤ secondObs t.P t.X t.Y v.1.val R U v.2.val :=
  sub_le_comm.mp (request_bound r hx t hξ hA ht)

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} {f : State × D → State}

def Realizes (ρ : Measure D) (f : State × D → State) (u k x ξ : ℝ) (A : Set ℝ)
    (μ ν : State) (t : Trial.{w} α γ) :=
  t.b.ξ = ξ/u^k ∧ t.b.A = zoom u x A ∧ t.μ = focus u k x μ ∧ t.ν = focus u k x ν ∧
  ∃ T : t.Ω → D, MeasurePreserving T t.P ρ ∧
    (∀ᵐ ω ∂t.P, t.X 1 ω = focus u k x (f (μ+ν,T ω))) ∧
    (∀ᵐ ω ∂t.P, t.Y 1 ω = focus u k x (f (μ,T ω)))

def FocusRealization (α γ : ℝ) (ρ : Measure D) (f : State × D → State)
    (u k x ξ : ℝ) (A : Set ℝ) (H C₂ : ℝ) :=
  ∀ μ ν : State, heat (2*H+4) 0 (focus u k x μ) ≤ C₂ →
    supported (focus u k x ν) → total (focus u k x ν) ≤ 1 →
    ∃ t : Trial.{w} α γ, Realizes ρ f u k x ξ A μ ν t

theorem first_request_use {h : FirstWindow.{w} α γ H C₂ c C}
    {hu : 0 < u} {hm : 0 ≤ M}
    (r : RequestBound (FirstWindow.requestOne.{w,j} h k u M 1 hu hm zero_lt_one) ξ A e)
    (hx : |x| ≤ M) (mf : Measurable f)
    (realize : FocusRealization.{w,_} α γ ρ f u k x ξ A H C₂) :
    UnitFirst ρ f u k x H C₂ C c e := by
  intro μ ν hμ hs hz
  obtain ⟨t,hξ,hA,h₀,h₁,T,hT,hx₁,hy₁⟩ := realize μ ν hμ hs hz
  have ht : heat (2*H+4) 0 t.μ ≤ C₂ := by rw [h₀]; exact hμ
  have a := sub_le_comm.mp (request_bound r hx t hξ hA ht)
  have p := pair_of_paths (b:=t.b) t.x t.y
  rw [h₁] at p a
  change c*total (focus u k x ν) - e ≤ ∫ i, unitPay f u k x H C c μ ν i ∂ρ
  rw [unitPay_integral mf hT p hx₁ hy₁]
  exact a

end Unified.VisitPair
