import UltimateL_DigitTable

/-! # Response play with an internal counter, finite support and collapse condition -/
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

variable {ω X T B E b Q S H W K D R g f A₀ p₀ V₀ τ : M.Domain}
set_predicate Position / position_m (s n A p V) in M :=
  ⟪∃ i j, kpair0_sat_l(s,i,j) ∧ kpair0_sat_l(i,n,A) ∧ kpair0_sat_l(j,p,V)⟫

theorem Position.unique {s n A p V m A' p' V' : M.Domain}
    (u : Position (M := M) s n A p V) (v : Position (M := M) s m A' p' V') :
    n = m ∧ A = A' ∧ p = p' ∧ V = V' := by
  obtain ⟨i,j,k,l,h⟩ := u
  obtain ⟨i',j',k',l',h'⟩ := v
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
  exact ⟨(kpair_injective_l M l l').1,(kpair_injective_l M l l').2,kpair_injective_l M h h'⟩

set_predicate Transition / transition_m (Q S f K D R g s t) in M :=
  ⟪∃ n A p V m A' p' V', Position(s,n,A,p,V) ∧ Position(t,m,A',p',V') ∧
    Formula.satisfies_isSuccessor_iff(m,n) ∧ Round(Q,S,f,K,D,R,g,n,A,p,A',p',V')⟫

structure Board (ω W Q S f K D R g A₀ p₀ V₀ τ N F J r : M.Domain) : Prop where
  arena : Arena (M := M) V₀ τ N F J r
  root : ∀ e, (∀ y, ¬ M.mem y e) → Position (M := M) r e A₀ p₀ V₀
  read : ∀ s, M.mem s N → ∃ n A p V, Position (M := M) s n A p V ∧
    M.MemberSubset A W ∧ Finite_d I ω A ∧ M.mem p A ∧ M.mem p Q ∧
    ∀ x, M.mem x V ↔ Entry_d M s x F
  next : ∀ s t, Entry_d M s t J → Transition (M := M) Q S f K D R g s t

def CollapseResponses (ω W Q S f K D R g B H : M.Domain) : Prop :=
  ∀ n A p V O, M.mem n ω → M.MemberSubset A W → Finite_d I ω A →
    Entry_d M p V H → M.mem O B → M.MemberSubset O V →
    ∃ A' p' V', M.MemberSubset A' W ∧ Finite_d I ω A' ∧ M.mem p' A' ∧
      Entry_d M p' V' H ∧ M.MemberSubset V' O ∧ Round (M := M) Q S f K D R g n A p A' p' V'

def Restricted (T V τ : M.Domain) : Prop := ∀ U, M.mem U τ ↔ M.mem U T ∧ M.MemberSubset U V

theorem board_exists (hw : M.IsOmega ω) (opens : OpenPoset (M := M) X T B E)
    (lab : Labels (M := M) B E Q S b H) (play : CollapseResponses C ω W Q S f K D R g B H)
    (init : M.MemberSubset A₀ W) (fin : Finite_d I ω A₀) (start : M.mem p₀ A₀)
    (pv : Entry_d M p₀ V₀ H) (rest : Restricted (M := M) T V₀ τ) :
    ∃ N F J r, Board C ω W Q S f K D R g A₀ p₀ V₀ τ N F J r := by
  have zf := Z
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet Z W
  obtain ⟨I₁,c₁⟩ := ZF.exists_cartesianProduct Z I ω Y
  obtain ⟨I₂,c₂⟩ := ZF.exists_cartesianProduct Z I Q B
  obtain ⟨I₃,c₃⟩ := ZF.exists_cartesianProduct Z I I₁ I₂
  obtainₛ N,hN := ⟪s ∈ I₃ | ∃ n ∈ ω, ∃ A p V, Position(s,n,A,p,V) ∧
    A ⊆ W ∧ Finite_d(ω,A) ∧ p ∈ A ∧ entry_sat_l(p,V,H) ∧ V ⊆ V₀⟫
  have make {n A p V} (hn : M.mem n ω) (sub : M.MemberSubset A W) (fa : Finite_d I ω A)
      (hp : M.mem p A) (ep : Entry_d M p V H) (vv : M.MemberSubset V V₀) :
      ∃ s, M.mem s N ∧ Position (M := M) s n A p V := by
    obtain ⟨i,ki⟩ := I.total n A
    obtain ⟨j,kj⟩ := I.total p V
    obtain ⟨s,ks⟩ := I.total i j
    have pos : Position (M := M) s n A p V := ⟨i,j,ks,ki,kj⟩
    have bd := lab.bounds _ _ ep
    exact ⟨s,(hN s).mpr ⟨(c₃ s).mpr ⟨i,(c₁ i).mpr ⟨n,hn,A,(pow A).mpr sub,ki⟩,
      j,(c₂ j).mpr ⟨p,bd.1,V,bd.2.1,kj⟩,ks⟩,n,hn,A,p,V,pos,sub,fa,hp,ep,vv⟩,pos⟩
  obtain ⟨Y',pr⟩ := ZF.exists_cartesianProduct Z I N V₀
  obtainₛ F,hF := ⟪a ∈ Y' | ∃ s x n A p V, kpair0_sat_l(a,s,x) ∧ Position(s,n,A,p,V) ∧ x ∈ V⟫
  have read {s n A p V} (hs : M.mem s N) (pos : Position (M := M) s n A p V)
      (vv : M.MemberSubset V V₀) (x) : M.mem x V ↔ Entry_d M s x F := by
    constructor
    · intro hx
      obtain ⟨a,k⟩ := I.total s x
      exact ⟨a,k,(hF a).mpr ⟨(pr a).mpr ⟨s,hs,x,vv x hx,k⟩,s,x,n,A,p,V,k,pos,hx⟩⟩
    · rintro ⟨a,k,ha⟩
      obtain ⟨_,s',x',_,_,_,_,k',pos',hx⟩ := (hF a).mp ha
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
      exact (pos.unique pos').2.2.2.symm ▸ hx
  obtainₛ J,_rel,hJ := ⟪s, t ∈ N | Transition(Q,S,f,K,D,R,g,s,t)⟫ using I
  obtain ⟨e,he,ew⟩ := hw.1.1
  obtain ⟨r,hr,ini⟩ := make ew init fin start pv (fun _ h => h)
  refine ⟨N,F,J,r,⟨hr,read hr ini (fun _ h => h),?_,?_⟩,?_,?_,fun s t h => ((hJ s t).mp h).2.2⟩
  · intro s hs
    obtain ⟨_,n,_,A,p,V,pos,_,_,_,ep,vv⟩ := (hN s).mp hs
    have o := (opens.carrier _).mp (lab.bounds _ _ ep).2.1
    exact ⟨V,(rest _).mpr ⟨o.1,vv⟩,o.2,read hs pos vv⟩
  · intro s hs U hu ne us
    obtain ⟨_,n,hn,A,p,V,pos,sub,fa,_,ep,vv⟩ := (hN s).mp hs
    obtain ⟨ut,uv⟩ := (rest _).mp hu
    have inside x hx := (read hs pos vv x).mpr (us x hx)
    obtain ⟨A',p',V',sub',fa',hp',ep',vo,step⟩ :=
      play n A p V U hn sub fa ep ((opens.carrier U).mpr ⟨ut,ne⟩) inside
    obtain ⟨m,suc,hm⟩ := hw.1.2 n hn
    have vv' x hx := uv x (vo x hx)
    obtain ⟨t,ht,pos'⟩ := make hm sub' fa' hp' ep' vv'
    have small x hx := vo x ((read ht pos' vv' x).mpr hx)
    exact ⟨t,ht,⟨(hJ _ _).mpr ⟨hs,ht,n,A,p,V,m,A',p',V',pos,pos',suc,step⟩,
      fun x hx => us x (small x hx)⟩,small⟩
  · intro z hz
    exact (Z.1.eq_of_same_members e z fun x => iff_of_false (he x) (hz x)) ▸ ini
  · intro s hs
    obtain ⟨_,n,_,A,p,V,pos,sub,fa,hp,ep,vv⟩ := (hN s).mp hs
    exact ⟨n,A,p,V,pos,sub,fa,hp,(lab.bounds _ _ ep).1,read hs pos vv⟩

end UltimateL.Intro.WeakCollapse
