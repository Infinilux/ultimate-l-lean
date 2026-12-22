import UltimateL_SteelTransport

/-! The branch test is first-order, so its complement can be separated
from the reals in the tower model. Q lists finite sequences by numbers. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u v t
variable {M : Structure.{u}} {D : Structure.{v}} {ι : Type t}

/-- The two finite graphs are successive prefixes of x. -/
set_predicate Step / step_m (Q x n m) in M :=
  ⟪∃ s t, rd_entry0_sat_l(n,s,Q) ∧ rd_entry0_sat_l(m,t,Q) ∧ s ⊆ t ∧ t ⊆ x ∧
    ∃ b ∈ t, b ∉ s ∧ ∀ c ∈ t, c ∉ s → Formula.satisfies_extensionalEq_iff_eq(c,b)⟫

set_predicate BadBranch / badBranch_m (w X Q p G x) in M :=
  ⟪∃ Y B F, Formula.satisfies_isOrdinal_iff(Y) ∧ fn0_sat_l(w,B,F) ∧
    (∀ n ∈ w, ∀ f, rd_entry0_sat_l(n,f,F) → fn0_sat_l(X,Y,f)) ∧
    ∀ n ∈ w, ∀ m ∈ w, Step(Q,x,n,m) → ∀ f h μ, rd_entry0_sat_l(n,f,F) →
      rd_entry0_sat_l(m,h,F) → rd_entry0_sat_l(m,μ,G) → Drops(μ,p,f,h)⟫

def Labels (w Q : M.Domain) : Prop :=
  (∃ S, Fn0_d (M := M) w S Q) ∧
  (∀ s, (∃ k, M.mem k w ∧ Fn0_d (M := M) k w s) ↔
    ∃ n, M.mem n w ∧ Rd_entry_d (M := M) n s Q) ∧
  ∀ n m s, Rd_entry_d (M := M) n s Q → Rd_entry_d (M := M) m s Q → n = m

theorem map_step (e : FullMap M D) {w S Q x n m : M.Domain} (fq : Fn0_d (M := M) w S Q) :
    Step (M := M) Q x n m ↔ Step (M := D) (e.map Q) (e.map x) (e.map n) (e.map m) := by
  constructor
  · rintro ⟨s,t,ns,mt,st,tx,b,bt,bs,one⟩
    refine ⟨_,_,mapped_edge e ns,mapped_edge e mt,mapped_sub e st,mapped_sub e tx,
      _,e.mem.mpr bt,fun h => bs (e.mem.mp h),?_⟩
    intro c hc neg
    obtain ⟨z,hz,rfl⟩ := (e.full _ _).mp hc
    exact congrArg e.map (one z hz (fun h => neg (e.mem.mpr h)))
  · rintro ⟨a,d,na,md,ad,dx,v,vd,va,one⟩
    obtain ⟨s,ns,rfl⟩ := read_edge e fq na
    obtain ⟨t,mt,rfl⟩ := read_edge e fq md
    obtain ⟨b,bt,rfl⟩ := (e.full _ _).mp vd
    exact ⟨s,t,ns,mt,fun z h => e.mem.mp (ad _ (e.mem.mpr h)),
      fun z h => e.mem.mp (dx _ (e.mem.mpr h)),b,bt,fun h => va (e.mem.mpr h),
      fun c hc neg => e.inj (one _ (e.mem.mpr hc) (fun h => neg (e.mem.mp h)))⟩

theorem branch_iff {w X Q p G S x : M.Domain} {r b : ι → M.Domain}
    (cover : Covers (M := M) w r) (fg : Fn0_d (M := M) w S G)
    (read : ∀ n, Rd_entry_d (M := M) (r n) (b n) G) :
    BadBranch (M := M) w X Q p G x ↔
      Descent (M := M) w X r b (fun n m => Step (M := M) Q x (r n) (r m)) (fun _ _ => p) := by
  have inside n := (fg.bound_l (read n)).1
  constructor
  · rintro ⟨Y,B,F,oy,ff,good,law⟩
    have pick n := ff.2.1 _ (inside n)
    let f n := Classical.choose (pick n)
    have edge n := (Classical.choose_spec (pick n)).2
    exact ⟨Y,f,oy,⟨B,F,ff,edge⟩,fun n => good _ (inside n) _ (edge n),
      fun n m h => law _ (inside n) _ (inside m) h _ _ _ (edge n) (edge m) (read m)⟩
  · rintro ⟨Y,f,oy,⟨B,F,ff,edge⟩,good,law⟩
    refine ⟨Y,B,F,oy,ff,?_,?_⟩
    · intro a ha y ay
      obtain ⟨n,rfl⟩ := cover a ha
      exact unique_edge ff (edge n) ay ▸ good n
    · intro a ha d hd h u v μ au dv dm
      obtain ⟨n,rfl⟩ := cover a ha
      obtain ⟨m,rfl⟩ := cover d hd
      rw [unique_edge ff au (edge n),unique_edge ff dv (edge m),unique_edge fg dm (read m)]
      exact law n m h

/-- A single degree of completeness. The rejection test is a descent
witness, with ordinals and function sequences internal to this model. -/
def Represents (w R A T : M.Domain) : Prop :=
  ∃ X Q p S G, Labels (M := M) w Q ∧ Fn0_d (M := M) X X p ∧ Fn0_d (M := M) w S G ∧
    (∀ n μ, Rd_entry_d (M := M) n μ G →
      FilterZF.Maximal_d (ℳ := M) X μ ∧ CompleteOn (M := M) T μ) ∧
    (∀ x, M.mem x R → ∀ n m μ ρ, Rd_entry_d (M := M) n μ G → Rd_entry_d (M := M) m ρ G →
      Step (M := M) Q x n m → Projects (M := M) μ ρ p) ∧
    ∀ x, M.mem x R → (M.mem x A ↔ ¬ BadBranch (M := M) w X Q p G x)

end UltimateL.Sealing.Measure
