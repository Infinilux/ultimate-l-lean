import RouteANamedResponse
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (K : M.Models KP)
local_alias "J" => kp_pair_l K

/-- Totalize a genuine smaller-cell response function on a moving ambient
domain, inside the SAME rudimentary universe U. No separation or choice
in U, and no graph coding axiom: G' = G ∪ ((B' ∖ B) × {d}). -/
theorem extend_moving_graph {U A B C D G d : M.Domain}
    (rud : Rd_closed_d U) (au : M.mem A U) (bu : M.mem B U)
    (gu : M.mem G U) (du : M.mem d U) (dd' : M.mem d D)
    (ab : M.MemberSubset A B) (cd : M.MemberSubset C D)
    (fn : M.IsSetFunctionFromTo J G A C) :
    ∃ G', M.mem G' U ∧ M.IsSetFunctionFromTo J G' B D ∧
      ∀ x y, Rd_entry_d x y G' ↔ Rd_entry_d x y G ∨ (M.mem x B ∧ ¬M.mem x A ∧ y=d) := by
  obtain ⟨I,iu,diff⟩ := rud.exists_l K .diff bu au bu
  obtain ⟨S,su,sg⟩ := rud.exists_l K .pair du du du
  obtain ⟨P,pu,box⟩ := rud.exists_l K .prod iu su iu
  obtain ⟨Q,qu,parts⟩ := rud.exists_l K .pair gu pu gu
  obtain ⟨G',g'u,un⟩ := rud.exists_l K .union qu qu qu
  have memb p : M.mem p G' ↔ M.mem p G ∨ M.mem p P := (un p).trans
    ⟨fun ⟨v,vQ,pv⟩ => ((parts v).mp vQ).elim (fun e => .inl (e ▸ pv)) (fun e => .inr (e ▸ pv)),
      fun h => h.elim (fun pg => ⟨G,(parts G).mpr (.inl rfl),pg⟩)
        (fun pp => ⟨P,(parts P).mpr (.inr rfl),pp⟩)⟩
  have row x y : Rd_entry_d x y G' ↔ Rd_entry_d x y G ∨ (M.mem x B ∧ ¬M.mem x A ∧ y=d) := by
    constructor
    · rintro ⟨p,hp,pg⟩
      rcases (memb p).mp pg with h|h
      · exact .inl ⟨p,hp,h⟩
      obtain ⟨a,b,ai,bs,pab⟩ := (box p).mp h
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp pab
      exact .inr ⟨((diff x).mp ai).1,((diff x).mp ai).2,((sg y).mp bs).elim id id⟩
    · rintro (⟨p,hp,pg⟩|⟨xb,na,rfl⟩)
      · exact ⟨p,hp,(memb p).mpr (.inl pg)⟩
      obtain ⟨p,hp⟩ := J.total x y
      exact ⟨p,hp,(memb p).mpr (.inr ((box p).mpr ⟨x,y,(diff x).mpr ⟨xb,na⟩,(sg y).mpr (.inl rfl),hp⟩))⟩
  have total x (xb : M.mem x B) : ∃ y, M.mem y D ∧ Rd_entry_d x y G' := by
    by_cases xa : M.mem x A
    · obtain ⟨y,yc,xy⟩ := fn.2.2 x xa
      exact ⟨y,cd y yc,(row x y).mpr (.inl xy)⟩
    exact ⟨d,dd',(row x d).mpr (.inr ⟨xb,xa,rfl⟩)⟩
  refine ⟨G',g'u,⟨⟨?_,?_⟩,?_,total⟩,row⟩
  · intro p h
    rcases (memb p).mp h with hg|hb
    · exact fn.1.1 p hg
    obtain ⟨x,y,_,_,hp⟩ := (box p).mp hb
    exact ⟨x,y,hp⟩
  · intro x y z hy hz
    rcases (row x y).mp hy with old | ⟨_,na,yd⟩
    · rcases (row x z).mp hz with oz|⟨_,na,_⟩
      · exact fn.1.2 x y z old oz
      exact (na (fn.input_mem_of_pairMember old)).elim
    rcases (row x z).mp hz with oz|⟨_,_,zd⟩
    · exact (na (fn.input_mem_of_pairMember oz)).elim
    exact yd.trans zd.symm
  · intro x
    constructor
    · intro xb
      obtain ⟨y,_,out⟩ := total x xb
      exact ⟨y,out⟩
    · rintro ⟨y,out⟩
      exact ((row x y).mp out).elim (fun e => ab _ (fn.input_mem_of_pairMember e)) (fun h => h.1)

/-- One true isolated instruction and its actual value-set, in the
original U. All other tags are absent (usable as the constant branch of
the unmodified GHLocalHullStep). -/
theorem singleton_dispatch {U k G : M.Domain} (rud : Rd_closed_d U)
    (ku : M.mem k U) (gu : M.mem G U) :
    ∃ T V, M.mem T U ∧ M.mem V U ∧ M.IsSetFunction J T ∧
      (∀ i L, Rd_entry_d i L T ↔ i=k ∧ L=G) ∧ (∀ L, M.mem L V ↔ ∃ i,Rd_entry_d i L T) := by
  obtain ⟨p,pp⟩ := J.total k G
  have pu := rud .opair k G k ku gu ku p (rd_opair_value_l K.1 pp)
  obtain ⟨T,tu,sing⟩ := rud.exists_l K .pair pu pu pu
  obtain ⟨V,vu,vr⟩ := rud.exists_l K .range tu tu tu
  have row i L : Rd_entry_d i L T ↔ i=k ∧ L=G := by
    constructor
    · rintro ⟨p',hp',h⟩
      have eq := ((sing p').mp h).elim id id
      exact kpair_injective_l M (eq ▸ hp') pp
    · rintro ⟨rfl,rfl⟩
      exact ⟨p,pp,(sing p).mpr (.inl rfl)⟩
  exact ⟨T,V,tu,vu,⟨fun p' h => ⟨k,G,((sing p').mp h).elim (fun e => e ▸ pp) (fun e => e ▸ pp)⟩,
    fun i L L' h h' => ((row i L).mp h).2.trans ((row i L').mp h').2.symm⟩,row,vr⟩
#print axioms extend_moving_graph
#print axioms singleton_dispatch
end UltimateL.RouteA
