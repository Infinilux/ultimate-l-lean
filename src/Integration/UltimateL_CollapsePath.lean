import UltimateL_CollapseArena

/-! # Reading an internal path as two increasing sequences -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

variable {ω W Q S f K D R g A₀ p₀ V₀ τ N F J r x h : M.Domain}

structure CollapsePath (ω W Q S f K D R g A₀ p₀ x a b : M.Domain) : Prop where
  sets : ∃ Y, M.IsSetFunctionFromTo I a ω Y
  conditions : M.IsSetFunctionFromTo I b ω Q
  start : ∀ e, M.mem e ω → (∀ y, ¬ M.mem y e) → Entry_d M e A₀ a ∧ Entry_d M e p₀ b
  data : ∀ n A p, Entry_d M n A a → Entry_d M n p b →
    M.MemberSubset A W ∧ Finite_d I ω A ∧ M.mem p A
  step : ∀ n m A p A' p', M.SuccessorOf m n → Entry_d M n A a → Entry_d M n p b →
    Entry_d M m A' a → Entry_d M m p' b →
    ∃ V', M.mem x V' ∧ Round (M := M) Q S f K D R g n A p A' p' V'

theorem path_exists (hw : M.IsOmega ω) (board : Board C ω W Q S f K D R g A₀ p₀ V₀ τ N F J r)
    (th : Thread (M := M) ω N F J r x h) :
    ∃ a b, CollapsePath C ω W Q S f K D R g A₀ p₀ x a b := by
  have zf := Z
  have timed : ∀ n, M.mem n ω → ∃ s A p V, Entry_d M n s h ∧ Position (M := M) s n A p V := by
    apply hw.induction
    · obtainₛ Y,hy := ⟪n ∈ ω | ∃ s A p V, entry_sat_l(n,s,h) ∧ Position(s,n,A,p,V)⟫
      exact ⟨Y,hy⟩
    · intro e he
      obtain ⟨z,hz,zw⟩ := hw.1.1
      have eq := Z.1.eq_of_same_members z e fun i => iff_of_false (hz i) (he i)
      exact ⟨r,A₀,p₀,V₀,th.2.1 e (eq ▸ zw) he,board.root e he⟩
    · rintro n hn ⟨s,A,p,V,ns,pos⟩ m suc
      obtain ⟨k,ks,hk⟩ := hw.1.2 n hn
      have hm : M.mem m ω := (Z.1.eq_of_same_members k m fun y => (ks y).trans (suc y).symm) ▸ hk
      obtain ⟨t,_,mt⟩ := th.1.2.1 m hm
      obtain ⟨i,_,_,_,j,A',p',V',u,v,ji,_⟩ :=
        board.next _ _ (th.2.2.2 n hn m hm suc _ _ ns mt).1
      obtain rfl := (pos.unique u).1
      obtain rfl := Z.1.eq_of_same_members m j fun y => (suc y).trans (ji y).symm
      exact ⟨t,A',p',V',mt,v⟩
  have info {n s A p V} (hn : M.mem n ω) (ns : Entry_d M n s h)
      (pos : Position (M := M) s n A p V) :
      M.MemberSubset A W ∧ Finite_d I ω A ∧ M.mem p A ∧ M.mem p Q ∧ M.mem x V := by
    have hs : M.mem s N := by
      exact (fn0_function_l (ZF.modelsKP Z) th.1).output_mem_of_pairMember ns
    obtain ⟨_,_,_,_,pos',sub,fin,hp,hq,read⟩ := board.read s hs
    obtain ⟨rfl,rfl,rfl,rfl⟩ := pos.unique pos'
    exact ⟨sub,fin,hp,hq,(read x).mpr (th.2.2.1 n hn s ns)⟩
  have single {n s t A p V A' p' V'} (_hn : M.mem n ω) (ns : Entry_d M n s h)
      (nt : Entry_d M n t h) (u : Position (M := M) s n A p V)
      (v : Position (M := M) t n A' p' V') : A = A' ∧ p = p' ∧ V = V' := by
    obtain rfl := (fn0_function_l (ZF.modelsKP Z) th.1).1.2 _ _ _ ns nt
    exact (u.unique v).2
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet Z W
  obtainₛ a,fa,ra := ⟪n ∈ ω ↦ A ∈ Y | A ∈ Y ∧ ∃ s p V, entry_sat_l(n,s,h) ∧
    Position(s,n,A,p,V)⟫ using I
  case total =>
    intro n hn
    obtain ⟨s,A,p,V,ns,u⟩ := timed n hn
    exact ⟨A,(pow A).mpr (info hn ns u).1,s,p,V,ns,u⟩
  case unique =>
    rintro n hn _ _ ⟨_,_,_,_,ns,u⟩ ⟨_,_,_,_,nt,v⟩
    exact (single hn ns nt u v).1
  obtainₛ b,fb,rb := ⟪n ∈ ω ↦ p ∈ Q | p ∈ Q ∧ ∃ s A V, entry_sat_l(n,s,h) ∧
    Position(s,n,A,p,V)⟫ using I
  case total =>
    intro n hn
    obtain ⟨s,A,p,V,ns,u⟩ := timed n hn
    exact ⟨p,(info hn ns u).2.2.2.1,s,A,V,ns,u⟩
  case unique =>
    rintro n hn _ _ ⟨_,_,_,_,ns,u⟩ ⟨_,_,_,_,nt,v⟩
    exact (single hn ns nt u v).2.1
  have pair {n A p} (na : Entry_d M n A a) (np : Entry_d M n p b) :
      ∃ s V, Entry_d M n s h ∧ Position (M := M) s n A p V := by
    obtain ⟨hn,_,s,q,V,ns,u⟩ := (ra _ _).mp na
    obtain ⟨_,_,t,_,_,nt,v⟩ := (rb _ _).mp np
    obtain rfl := (single hn ns nt u v).2.1
    exact ⟨s,V,ns,u⟩
  refine ⟨a,b,⟨Y,fa⟩,fb,?_,?_,?_⟩
  · intro e he z
    have er := th.2.1 e he z
    have pos := board.root e z
    have d := info he er pos
    have sub := (pow A₀).mpr d.1
    exact ⟨(ra _ _).mpr ⟨he,sub,r,p₀,V₀,er,pos⟩,
      (rb _ _).mpr ⟨he,d.2.2.2.1,r,A₀,V₀,er,pos⟩⟩
  · intro n A p na np
    obtain ⟨s,V,ns,u⟩ := pair na np
    have d := info (fa.input_mem_of_pairMember na) ns u
    exact ⟨d.1,d.2.1,d.2.2.1⟩
  · intro n m A p A' p' suc na np ma mp
    obtain ⟨s,V,ns,u⟩ := pair na np
    obtain ⟨t,V',mt,v⟩ := pair ma mp
    have hm := fa.input_mem_of_pairMember ma
    have step := th.2.2.2 n (fa.input_mem_of_pairMember na) m hm suc s t ns mt
    obtain ⟨_,_,_,_,_,_,_,_,u',v',_,rd⟩ := board.next _ _ step.1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := u.unique u'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := v.unique v'
    exact ⟨V',(info hm mt v).2.2.2.2,rd⟩

end UltimateL.Intro.WeakCollapse
